module

public import J2.Five357.Pull

/-! # The weights after quadratic inversion -/

@[expose] public section
noncomputable section
namespace J2.Five357
open MvPolynomial Residue

variable {K : Type*} [Field K] {P A : Plane K} {δ : K} {E r : ℕ}

theorem disc_top {a b : ℤ} (δ : K) (hb : 0 ≤ b) :
    Top (dir a b) (disc δ) (b+b) := by
  have hd : Bound (dir a b) (disc δ) (b+b) :=
    (bound_y _ _).mul ((bound_y _ _).sub ((bound_C _ _).mono hb))
  have hv : idx 0 2 ∈ (disc δ).support := by
    apply MvPolynomial.mem_support_iff.mpr
    rw [← border_coeff,disc,map_mul,map_sub,border_y,border_C]
    simp
  exact top_of_mem hd hv (by rw [wt_idx,dir_one]; ring)

theorem disc_ne (δ : K) : disc δ ≠ 0 :=
  (disc_top (a := 0) (b := 0) δ le_rfl).nonzero

theorem line_entry (P : Plane K) (i j : ℕ) : entry (line K P) (i+j) j = entry P i j := by
  simpa [line,zoom] using entry_zoom 1 (by decide : 0 < 1) P i j

theorem Pull.transfer (h : Pull E δ P A) {a b L : ℤ} (hb : 0 ≤ b)
    (hp : Bound (dir (a+(b+b)) b) (invert 1 (2*E) P) L) :
    Bound (dir a (a+b)) A (L-E*(b+b)) := by
  have hd := disc_top (a := a) δ hb
  have hr : Bound (dir a b) (disc δ^E * line K A) L := by
    rw [h]
    exact hp.subst ((bound_x K _).mul hd.bound) (bound_y _ _)
  by_cases hn : line K A = 0
  · rw [line_injective (hn.trans (map_zero (line K)).symm)]
    exact bound_zero _ _
  obtain ⟨u,hu⟩ := top_exists (dir a b) hn
  have hl := ((hd.pow E).mul hu).le hr
  intro m hm
  have ht : idx (m 0+m 1) (m 1) ∈ (line K A).support := by
    apply MvPolynomial.mem_support_iff.mpr
    rw [← entry,line_entry,entry,idx_eta]
    exact MvPolynomial.mem_support_iff.mp hm
  have hh := hu.bound _ ht
  rw [wt_idx,Nat.cast_add,dir_zero,dir_one] at hh
  rw [wt_dir]
  linear_combination hh + hl

theorem Pull.weight (h : Pull (3*r) δ P A)
    (hw : Bound (dir 1 1) P (↑(2*(3*r):ℕ))) (hp : Bound (inward 10 17) P (-↑(50*r:ℕ))) :
    Bound (dir 3 10) A (↑(10*r:ℕ)) := by
  have hm : Bound (dir 17 7) (invert 1 (2*(3*r)) P) (↑(52*r:ℕ)) := by
    intro d hd
    obtain ⟨m,he,rfl⟩ := reindex_hit hd
    have hl := hp _ he
    have := hw _ he
    rw [wt_dir] at this
    rw [wt_inward] at hl
    rw [wt_dir,idx_left,idx_right,wt_dir]
    norm_num
    omega
  exact (h.transfer (a := 3) (b := 7) (by decide) hm).mono (by omega)

theorem Pull.first_degree (h : Pull 21 δ P A) (hp : Bound (inward 10 17) P (-350)) :
    Bound ordinary A 21 := by
  have hm : Bound (dir 1 0) (invert 1 (2*21) P) 21 := by
    intro d hd
    obtain ⟨m,he,rfl⟩ := reindex_hit hd
    have hl := hp _ he
    rw [wt_inward] at hl
    rw [wt_dir,idx_left,idx_right,wt_dir]
    norm_num
    omega
  have hh := h.transfer (a := 1) (b := 0) (by decide) hm
  intro m he
  have := hh m he
  rw [wt_ordinary,degree_pair]
  rw [wt_dir] at this
  omega

end J2.Five357
