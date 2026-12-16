import Target

open scoped List

private def depth3bRunsNat (gates : List (Finset ℕ)) (layers : ℕ) : Prop :=
  ∃ layer : ℕ → ℕ,
    (∀ i < gates.length, layer i < layers) ∧
    ∀ j < gates.length, ∀ i < j,
      (gates.getD i ∅ ∩ gates.getD j ∅).Nonempty → layer i < layer j

private theorem depth3b_runsNat_iff (gates : List (Finset ℕ)) (d : ℕ) :
    depth3bRunsNat gates d ↔ gfrRunsIn gates d := by
  constructor
  · rintro ⟨layer, hbound, horder⟩
    refine ⟨fun i => ⟨layer i.val, hbound _ i.isLt⟩, ?_⟩
    rintro i j hij ⟨x, hxi, hxj⟩
    apply horder _ j.isLt _ hij
    rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
    exact ⟨x, Finset.mem_inter.mpr ⟨hxi, hxj⟩⟩
  · rintro ⟨layer, horder⟩
    let lay (i : ℕ) := if hi : i < gates.length then (layer ⟨i, hi⟩).val else 0
    refine ⟨lay, ?_, ?_⟩
    · intro i hi
      simp [lay, hi]
    · intro j hj i hij h
      have hi := hij.trans hj
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
      obtain ⟨x, hx⟩ := h
      have hs := Finset.mem_inter.mp hx
      have ho := horder ⟨i, hi⟩ ⟨j, hj⟩ hij ⟨x, hs.1, hs.2⟩
      simpa [lay, hi, hj] using ho

private def depth3bSupportModel (N : ℕ) (P R : Finset ℕ) : List (Finset ℕ) :=
  let bonds := List.range N
  let first := (bonds.filter fun j => j ∉ P).reverse.map gfrBondSupport
  let second := (bonds.filter fun j => j ∈ P ∨ j ∈ R).map gfrBondSupport
  let middle := first ++ [{0}] ++ second
  if N ∈ P then middle ++ [{N}] else [{N}] ++ middle

private theorem depth3b_support_eq (theta : List GFRInhomogeneity) (N : ℕ)
    (hN : theta.length = N + 1) (hterminal : theta.getLast? ≠ some .rho) :
    gfrCircuitSupports theta = depth3bSupportModel N
      ((Finset.range (N + 1)).filter (fun i => theta[i]? = some .plusKappa))
      ((Finset.range (N + 1)).filter (fun i => theta[i]? = some .rho)) := by
  let bonds := List.range N
  let P := (Finset.range (N + 1)).filter (fun i => theta[i]? = some .plusKappa)
  let R := (Finset.range (N + 1)).filter (fun i => theta[i]? = some .rho)
  have hinside (j : ℕ) (hj : j ∈ bonds) : j < theta.length := by
    have hjN := List.mem_range.mp hj
    omega
  have hlast : theta.getLast? = theta[N]? := by
    rw [List.getLast?_eq_getElem?, hN]
    simp
  have hd : (bonds.filter (fun i => decide (theta[i]? ≠ some .plusKappa))) =
      bonds.filter (fun i => decide (i ∉ P)) := by
    apply List.filter_congr
    intro j hj
    have hi : j < N + 1 := by have h := hinside j hj; omega
    simp [P, hi]
  have ha : (bonds.filter (fun i => decide (theta[i]? ≠ some .minusKappa))) =
      bonds.filter (fun i => decide (i ∈ P ∨ i ∈ R)) := by
    apply List.filter_congr
    intro j hj
    have hi := hinside j hj
    have hjN : j < N + 1 := by omega
    rw [List.getElem?_eq_getElem hi]
    cases h : theta[j] <;> simp [P, R, hjN, List.getElem?_eq_getElem hi, h]
  have hNP : N ∈ P ↔ theta[N]? = some .plusKappa := by simp [P]
  simp only [gfrCircuitSupports, depth3bSupportModel, hN, Nat.add_sub_cancel, List.filter_reverse]
  change (if theta.getLast? = some .minusKappa then _ else _) = (if N ∈ P then _ else _)
  rw [hd, ha]
  rw [hlast] at hterminal ⊢
  by_cases hm : theta[N]? = some .minusKappa
  · have hn : N ∉ P := by simp [hNP, hm]
    rw [ite_eq_left hm, ite_eq_right hn]
    rfl
  · have hi : N < theta.length := by omega
    have hp : theta[N]? = some .plusKappa := by
      rw [List.getElem?_eq_getElem hi] at hm hterminal ⊢
      cases h : theta[N] <;> simp_all
    rw [ite_eq_right hm, ite_eq_left (hNP.mpr hp)]

private theorem depth3b_bond_overlap (a b : ℕ)
    (h : (gfrBondSupport a ∩ gfrBondSupport b).Nonempty) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  rcases h with ⟨x, hx⟩
  simp [gfrBondSupport] at hx
  omega

private theorem depth3b_point_overlap {a b : ℕ}
    (h : (({a} : Finset ℕ) ∩ gfrBondSupport b).Nonempty) : a = b ∨ a = b + 1 := by
  rcases h with ⟨x, hx⟩
  have h := Finset.mem_inter.mp hx
  have hx' := Finset.mem_singleton.mp h.1
  simpa [gfrBondSupport, hx'] using h.2

private theorem depth3b_overlap_symm {a b : Finset ℕ} (h : (a ∩ b).Nonempty) :
    (b ∩ a).Nonempty := by simpa [Finset.inter_comm] using h

private theorem depth3b_neighbor_overlap (j : ℕ) :
    (gfrBondSupport j ∩ gfrBondSupport (j + 1)).Nonempty := by
  exact ⟨j + 1, by simp [gfrBondSupport]⟩

private theorem depth3b_sublist_pair {l : List ℕ} (hs : l.Pairwise (· < ·))
    {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a < b) : [a,b] <+ l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    have hs' := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' := (List.mem_cons.mp hb).resolve_left (Nat.ne_of_gt hab)
      exact (List.singleton_sublist.mpr hb').cons_cons _
    · have hb' := (List.mem_cons.mp hb).resolve_left (by
        intro he
        subst b
        exact (Nat.not_lt_of_ge (Nat.le_of_lt (hs'.1 a ha'))) hab)
      exact (ih hs'.2 ha' hb').cons _

private theorem depth3b_sublist_triple {l : List ℕ} (hs : l.Pairwise (· < ·))
    {a b c : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a < b) (hbc : b < c) :
    [a,b,c] <+ l := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    have hs' := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' := (List.mem_cons.mp hb).resolve_left (Nat.ne_of_gt hab)
      have hc' := (List.mem_cons.mp hc).resolve_left (Nat.ne_of_gt (hab.trans hbc))
      exact (depth3b_sublist_pair hs'.2 hb' hc' hbc).cons_cons _
    · have hxa := hs'.1 a ha'
      have hb' := (List.mem_cons.mp hb).resolve_left (Nat.ne_of_gt (hxa.trans hab))
      have hc' := (List.mem_cons.mp hc).resolve_left (Nat.ne_of_gt (hxa.trans (hab.trans hbc)))
      exact (ih hs'.2 ha' hb' hc').cons _

private theorem depth3b_four_layers {gates : List (Finset ℕ)} {layers : ℕ}
    (hr : depth3bRunsNat gates layers)
    {a b c d : Finset ℕ} (hsub : [a,b,c,d] <+ gates)
    (hab : (a ∩ b).Nonempty) (hbc : (b ∩ c).Nonempty) (hcd : (c ∩ d).Nonempty) :
    4 ≤ layers := by
  obtain ⟨layer, hbound, horder⟩ := hr
  obtain ⟨idx, hmap, hsorted⟩ := List.sublist_eq_map_getElem hsub
  have hlen : idx.length = 4 := by
    simpa using (congrArg List.length hmap).symm
  let i (k : Fin 4) := idx[k.val]'(by omega)
  have hlt (j k : Fin 4) (hjk : j < k) : (i j).val < (i k).val :=
    hsorted.rel_getElem_of_lt (by omega) (by omega) hjk
  have hget (k : Fin 4) : gates.getD (i k).val ∅ = [a,b,c,d].getD k.val ∅ := by
    have e := congrArg (fun l : List (Finset ℕ) => l.getD k.val ∅) hmap.symm
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, i, hlen] using e
  have h01 := horder (i 1).val (i 1).isLt (i 0).val (hlt 0 1 (by decide)) (by
    rw [hget 0, hget 1]
    exact hab)
  have h12 := horder (i 2).val (i 2).isLt (i 1).val (hlt 1 2 (by decide)) (by
    rw [hget 1, hget 2]
    exact hbc)
  have h23 := horder (i 3).val (i 3).isLt (i 2).val (hlt 2 3 (by decide)) (by
    rw [hget 2, hget 3]
    exact hcd)
  have hend := hbound (i 3).val (i 3).isLt
  omega

private theorem depth3b_lower (N : ℕ) (M R : Finset ℕ) {layers : ℕ}
    (hR : R ⊆ Finset.range N) (hd : Disjoint M R) (hRpos : R.Nonempty)
    (hfit : depth3bRunsNat (depth3bSupportModel N M R) layers) : 4 ≤ layers := by
  obtain ⟨j, hj⟩ := hRpos
  have hJR := Finset.mem_range.mp (hR hj)
  have hjM : j ∉ M := fun h => (Finset.disjoint_left.mp hd) h hj
  let bonds := List.range N
  let D := bonds.filter fun x => x ∉ M
  let A := bonds.filter fun x => x ∈ M ∨ x ∈ R
  let desc := D.reverse.map gfrBondSupport
  let asc := A.map gfrBondSupport
  let left : List (Finset ℕ) := [{0}]
  let right : List (Finset ℕ) := [{N}]
  let middle := desc ++ left ++ asc
  have jd (x : ℕ) (hu : x < N) (hm : x ∉ M) : x ∈ D := by
    simp [D, bonds, hu, hm]
  have ja (x : ℕ) (hu : x < N) (hm : x ∈ M ∨ x ∈ R) : x ∈ A := by
    simp [A, bonds, hu, hm]
  have ds : D.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have asorted : A.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hjd := jd j hJR hjM
  have hja := ja j hJR (Or.inr hj)
  have sdj : [gfrBondSupport j] <+ desc :=
    (List.singleton_sublist.mpr (List.mem_reverse.mpr hjd)).map _
  have saj : [gfrBondSupport j] <+ asc := (List.singleton_sublist.mpr hja).map _
  let L : Finset ℕ := if j = 0 then {0} else gfrBondSupport (j - 1)
  have hleft : (gfrBondSupport j ∩ L).Nonempty := by
    by_cases he : j = 0
    · exact ⟨0, by simp [L, he, gfrBondSupport]⟩
    · have hsub : j - 1 + 1 = j := by omega
      simpa [L, he, hsub] using depth3b_overlap_symm (depth3b_neighbor_overlap (j - 1))
  have trip : [gfrBondSupport j, L, gfrBondSupport j] <+ middle := by
    by_cases he : j = 0
    · simpa [middle, L, he, left, desc, asc] using (sdj.append (List.Sublist.refl left)).append saj
    · by_cases hm : j - 1 ∈ M
      · have sa := (depth3b_sublist_pair asorted (ja (j - 1) (by omega) (Or.inl hm))
          hja (by omega)).map gfrBondSupport
        simpa [middle, L, he, desc, asc] using (sdj.append (List.nil_sublist left)).append sa
      · have sd := (depth3b_sublist_pair ds (jd (j - 1) (by omega) hm) hjd (by omega)).reverse.map
          gfrBondSupport
        simpa [middle, L, he, desc, asc] using (sd.append (List.nil_sublist left)).append saj
  by_cases htop : j + 1 = N
  · have hright : (({N} : Finset ℕ) ∩ gfrBondSupport j).Nonempty :=
      ⟨N, by simp [gfrBondSupport, htop]⟩
    by_cases hnM : N ∈ M
    · apply depth3b_four_layers hfit _ hleft (depth3b_overlap_symm hleft) (depth3b_overlap_symm hright)
      simpa [depth3bSupportModel, hnM, middle, desc, asc, D, A, bonds, left, right] using
        trip.append (List.Sublist.refl right)
    · apply depth3b_four_layers hfit _ hright hleft (depth3b_overlap_symm hleft)
      simpa [depth3bSupportModel, hnM, middle, desc, asc, D, A, bonds, left, right] using
        (List.Sublist.refl right).append trip
  · have hlt : j + 1 < N := by omega
    have hright := depth3b_neighbor_overlap j
    by_cases hrM : j + 1 ∈ M
    · have sa := (depth3b_sublist_pair asorted hja
         (ja (j + 1) hlt (Or.inl hrM)) (by omega)).map gfrBondSupport
      have four : [gfrBondSupport j, L, gfrBondSupport j, gfrBondSupport (j + 1)] <+ middle := by
        by_cases h₀ : j = 0
        · simpa [middle, L, h₀, left, desc, asc] using (sdj.append (List.Sublist.refl left)).append sa
        · by_cases hm : j - 1 ∈ M
          · have sa' : [j - 1, j, j + 1] <+ A := by
              exact depth3b_sublist_triple asorted (ja (j - 1) (by omega) (Or.inl hm))
                hja (ja (j + 1) hlt (Or.inl hrM)) (by omega) (by omega)
            simpa [middle, L, h₀, desc, asc] using (sdj.append (List.nil_sublist left)).append
              (sa'.map gfrBondSupport)
          · have sd := (depth3b_sublist_pair ds (jd (j - 1) (by omega) hm)
              hjd (by omega)).reverse.map gfrBondSupport
            simpa [middle, L, h₀, desc, asc] using (sd.append (List.nil_sublist left)).append sa
      apply depth3b_four_layers hfit _ hleft (depth3b_overlap_symm hleft) hright
      by_cases hnM : N ∈ M
      · simpa [depth3bSupportModel, hnM, middle, desc, asc, D, A, bonds, left, right] using
          four.trans (List.sublist_append_left middle right)
      · simpa [depth3bSupportModel, hnM, middle, desc, asc, D, A, bonds, left, right] using
          four.trans (List.sublist_append_right right middle)
    · have sd := (depth3b_sublist_pair ds hjd
          (jd (j + 1) hlt hrM) (by omega)).reverse.map gfrBondSupport
      have four : [gfrBondSupport (j + 1), gfrBondSupport j, L, gfrBondSupport j] <+ middle := by
        by_cases h₀ : j = 0
        · simpa [middle, L, h₀, left, desc, asc] using (sd.append (List.Sublist.refl left)).append saj
        · by_cases hm : j - 1 ∈ M
          · have sa := (depth3b_sublist_pair asorted (ja (j - 1) (by omega) (Or.inl hm))
              hja (by omega)).map gfrBondSupport
            simpa [middle, L, h₀, desc, asc] using (sd.append (List.nil_sublist left)).append sa
          · have sd' : [j - 1, j, j + 1] <+ D :=
              depth3b_sublist_triple ds (jd (j - 1) (by omega) hm) hjd
                (jd (j + 1) hlt hrM) (by omega) (by omega)
            simpa [middle, L, h₀, desc, asc] using ((sd'.reverse.map gfrBondSupport).append
              (List.nil_sublist left)).append saj
      apply depth3b_four_layers hfit _ (depth3b_overlap_symm hright) hleft (depth3b_overlap_symm hleft)
      by_cases hnM : N ∈ M
      · simpa [depth3bSupportModel, hnM, middle, desc, asc, D, A, bonds, left, right] using
          four.trans (List.sublist_append_left middle right)
      · simpa [depth3bSupportModel, hnM, middle, desc, asc, D, A, bonds, left, right] using
          four.trans (List.sublist_append_right right middle)


private def depth3_descentLayer (j : ℕ) : ℕ := if j % 3 = 0 then 0 else 1

private def depth3_ascentLayer (j : ℕ) : ℕ := if j % 3 = 1 then 2 else 3

private def depth3_ordered (a b : Finset ℕ × ℕ) : Prop :=
  (a.1 ∩ b.1).Nonempty → a.2 < b.2

private theorem depth3b_upper (N : ℕ) (hmodN : N % 3 = 1)
    (P R : Finset ℕ) (hterm : N ∈ P)
    (hP : ∀ j, j < N → j % 3 = 1 → j ∈ P)
    (hA : ∀ j, j ∈ P ∨ j ∈ R → j % 3 ≠ 0) :
    depth3bRunsNat (depth3bSupportModel N P R) 4 := by
  let bonds := List.range N
  let desc := (bonds.filter fun j => j ∉ P).reverse
  let asc := bonds.filter fun j => j ∈ P ∨ j ∈ R
  let D := desc.map fun j => (gfrBondSupport j, depth3_descentLayer j)
  let A := asc.map fun j => (gfrBondSupport j, depth3_ascentLayer j)
  let L : Finset ℕ × ℕ := ({0}, 1)
  let U : Finset ℕ × ℕ := ({N}, 3)
  let gates := (D ++ L :: A) ++ [U]
  have hgates : depth3bSupportModel N P R = gates.map Prod.fst := by
    simp [depth3bSupportModel, hterm, gates, U, D, L, A, desc, asc, bonds, List.map_map, List.append_assoc, Function.comp_def]
  have hDesc (j : ℕ) (hj : j ∈ desc) : j < N ∧ j % 3 ≠ 1 := by
    have hh := List.mem_filter.mp (List.mem_reverse.mp hj)
    have hj' := List.mem_range.mp hh.1
    have hjM : j ∉ P := of_decide_eq_true hh.2
    exact ⟨hj', fun h => hjM (hP j hj' h)⟩
  have hAsc (j : ℕ) (hj : j ∈ asc) : j < N ∧ j % 3 ≠ 0 := by
    have hh := List.mem_filter.mp hj
    have hj' := List.mem_range.mp hh.1
    have hjMR : j ∈ P ∨ j ∈ R := of_decide_eq_true hh.2
    exact ⟨hj', hA j hjMR⟩
  have hDpair : D.Pairwise depth3_ordered := by
    rw [List.pairwise_map]
    have hOrd : desc.Pairwise (· > ·) :=
      (List.Pairwise.filter (fun j => decide (j ∉ P)) List.pairwise_lt_range).reverse
    apply hOrd.imp_of_mem
    intro a b ha hb hab hov
    have h₁ := hDesc a ha
    have h₂ := hDesc b hb
    have hi := depth3b_bond_overlap a b hov
    have hd : a = b + 1 := by omega
    have ha' : a % 3 = 0 := by omega
    have hb' : b % 3 ≠ 0 := by omega
    simp [depth3_descentLayer, ha', hb']
  have hApair : A.Pairwise depth3_ordered := by
    rw [List.pairwise_map]
    have hOrd : asc.Pairwise (· < ·) :=
      List.Pairwise.filter (fun j => decide (j ∈ P ∨ j ∈ R)) List.pairwise_lt_range
    apply hOrd.imp_of_mem
    intro a b ha hb hab hov
    have h₁ := hAsc a ha
    have h₂ := hAsc b hb
    have hi := depth3b_bond_overlap a b hov
    have hd : b = a + 1 := by omega
    have ha' : a % 3 = 1 := by omega
    have hb' : b % 3 ≠ 1 := by omega
    simp [depth3_ascentLayer, ha', hb']
  have hDsmall (j : ℕ) : depth3_descentLayer j < 2 := by
    unfold depth3_descentLayer
    split <;> decide
  have hAsmall (j : ℕ) : depth3_ascentLayer j < 4 := by
    unfold depth3_ascentLayer
    split <;> decide
  have hpair : gates.Pairwise depth3_ordered := by
    apply List.pairwise_append.mpr
    refine ⟨?_, by simp, ?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨hDpair, List.pairwise_cons.mpr ⟨?_, hApair⟩, ?_⟩
      · intro g hg
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
        intro _
        change 1 < depth3_ascentLayer j
        unfold depth3_ascentLayer
        split <;> decide
      · intro g hg b hb
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
        rcases List.mem_cons.mp hb with rfl | ha
        · intro hov
          have hi := depth3b_point_overlap (depth3b_overlap_symm hov)
          have hjzero : j = 0 := by omega
          change depth3_descentLayer j < 1
          simp [depth3_descentLayer, hjzero]
        · obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
          intro _
          change depth3_descentLayer j < depth3_ascentLayer k
          unfold depth3_ascentLayer
          have hh := hDsmall j
          split <;> omega
    · intro g hg b hb
      obtain rfl := List.mem_singleton.mp hb
      rcases List.mem_append.mp hg with hd | hl
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
        intro _
        change depth3_descentLayer j < 3
        have hh := hDsmall j
        omega
      · rcases List.mem_cons.mp hl with rfl | ha
        · intro _
          change 1 < 3
          decide
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
          intro hov
          have hi := depth3b_point_overlap (depth3b_overlap_symm hov)
          have hs := hAsc j hj
          omega
  have hsmall : ∀ g ∈ gates, g.2 < 4 := by
    intro g hg
    rcases List.mem_append.mp hg with hm | hu
    · rcases List.mem_append.mp hm with hd | ha
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
        have hh := hDsmall j
        change depth3_descentLayer j < 4
        omega
      · rcases List.mem_cons.mp ha with rfl | ha'
        · change 1 < 4
          decide
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha'
          exact hAsmall j
    · obtain rfl := List.mem_singleton.mp hu
      change 3 < 4
      decide
  rw [hgates]
  refine ⟨fun i => (gates.getD i (∅,0)).2, ?_, ?_⟩
  · intro i hi
    have hi' : i < gates.length := by simpa using hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using
      hsmall gates[i] (List.getElem_mem hi')
  · intro j hj i hi hov
    have hj' : j < gates.length := by simpa using hj
    have hi' : i < gates.length := hi.trans hj'
    have hh := hpair.rel_getElem_of_lt hi' hj' hi
    simp only [depth3_ordered] at hh
    apply hh |> fun hp => by
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        List.getElem?_eq_getElem hj'] using hp (by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
            List.getElem?_eq_getElem hj'] using hov)


private def depth3bLabel (r j : ℕ) : GFRInhomogeneity :=
  if j % 3 = 0 then .minusKappa
  else if j % 3 = 2 ∧ j / 3 < r then .rho
  else .plusKappa

theorem wishpool_solution : wishpool_target_prop := by
  intro m r hm hr hmr
  let N := 3 * m - 2
  let label := depth3bLabel r
  let theta := gfrConjecture3bLayout m r
  let P := (Finset.range (N + 1)).filter (fun i => theta[i]? = some .plusKappa)
  let R := (Finset.range (N + 1)).filter (fun i => theta[i]? = some .rho)
  have hlen : N + 1 = 3 * m - 1 := by dsimp [N]; omega
  have htheta : theta = (List.range (N + 1)).map label := by
    rw [hlen]
    rfl
  have hmodN : N % 3 = 1 := by dsimp [N]; omega
  have hlenTheta : theta.length = N + 1 := by simp [htheta]
  have hlookup (i : ℕ) (hi : i < N + 1) : theta[i]? = some (label i) := by
    simp [htheta, List.getElem?_range hi]
  have hplus (i : ℕ) (hi : i % 3 = 1) : label i = .plusKappa := by
    simp [label, depth3bLabel, hi]
  have hminus (i : ℕ) : label i = .minusKappa ↔ i % 3 = 0 := by
    simp [label, depth3bLabel]
    split <;> simp_all
  have hrho (i : ℕ) : label i = .rho ↔ i % 3 = 2 ∧ i / 3 < r := by
    simp [label, depth3bLabel]
    split <;> simp_all
  have count_eq (t : GFRInhomogeneity) :
      (theta.filter fun x => decide (x = t)).length =
      ((Finset.range (N + 1)).filter (fun i => label i = t)).card := by
    rw [htheta, List.filter_map, List.length_map]
    let p (i : ℕ) := decide (label i = t)
    change ((List.range (N + 1)).filter p).length = _
    rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range), List.toFinset_filter]
    congr 1
    ext i
    simp [p]
  have hminusSet : (Finset.range (N + 1)).filter (fun i => label i = .minusKappa) =
      (Finset.range m).image (fun j => 3 * j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hminus]
    constructor
    · rintro ⟨hi, hz⟩
      exact ⟨i / 3, by dsimp [N] at hi; omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by dsimp [N]; omega, by omega⟩
  have hrhoSet : (Finset.range (N + 1)).filter (fun i => label i = .rho) =
      (Finset.range r).image (fun j => 3 * j + 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hrho]
    constructor
    · rintro ⟨hi, hz, hr'⟩
      exact ⟨i / 3, hr', by omega⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by dsimp [N]; omega, by omega, by omega⟩
  have hterm : theta.getLast? ≠ some .rho := by
    rw [List.getLast?_eq_getElem?, hlenTheta, Nat.add_sub_cancel,
      hlookup N (by omega), hplus N hmodN]
    decide
  refine ⟨⟨hlenTheta.trans hlen, ?_, ?_, hterm⟩, ?_, ?_⟩
  · rw [count_eq, hminusSet, Finset.card_image_of_injective _ (by intro i j e; dsimp at e; omega),
      Finset.card_range]
  · rw [count_eq, hrhoSet, Finset.card_image_of_injective _ (by intro i j e; dsimp at e; omega),
      Finset.card_range]
  · apply (depth3b_runsNat_iff _ _).mp
    rw [depth3b_support_eq theta N hlenTheta hterm]
    apply depth3b_upper N hmodN P R
    · simp [P, hlookup N (by omega), hplus N hmodN]
    · intro i hi hmod
      have hi' : i < N + 1 := by omega
      simp [P, hi', hlookup i hi', hplus i hmod]
    · intro i hi hz
      rcases hi with hi | hi
      · have hmem := Finset.mem_filter.mp hi
        have hi' := Finset.mem_range.mp hmem.1
        have hOpt := hmem.2
        rw [hlookup i hi', (hminus i).mpr hz] at hOpt
        cases hOpt
      · have hmem := Finset.mem_filter.mp hi
        have hi' := Finset.mem_range.mp hmem.1
        have hOpt := hmem.2
        rw [hlookup i hi', Option.some.injEq] at hOpt
        have hmod := ((hrho i).mp hOpt).1
        omega
  · intro other d had hfit
    obtain ⟨hlenOther, _, hcount, hterminal⟩ := had
    have hlenOther' := hlenOther.trans hlen.symm
    apply (depth3b_runsNat_iff _ _).mpr at hfit
    rw [depth3b_support_eq other N hlenOther' hterminal] at hfit
    have hlast : other.getLast? = other[N]? := by
      rw [List.getLast?_eq_getElem?, hlenOther', Nat.add_sub_cancel]
    apply depth3b_lower N _ _ _ _ _ hfit
    · intro j hj
      have hh := Finset.mem_filter.mp hj
      have hbound := Finset.mem_range.mp hh.1
      have hn : j ≠ N := by
        intro h
        exact hterminal (hlast.trans (h ▸ hh.2))
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.disjoint_left]
      intro j hp hq
      have e := (Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2
      cases e
    · have hlenpos : 0 < (other.filter (fun t => decide (t = .rho))).length := by omega
      obtain ⟨t, ht⟩ := List.length_pos_iff_exists_mem.mp hlenpos
      have ht' := List.mem_filter.mp ht
      have et : t = .rho := of_decide_eq_true ht'.2
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ht'.1
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlenOther' ▸ hi), ?_⟩⟩
      rw [List.getElem?_eq_getElem hi, he, et]
