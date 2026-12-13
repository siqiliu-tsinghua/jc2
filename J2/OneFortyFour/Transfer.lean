module

public import J2.OneFortyFour.Band

/-! # Transporting the boundary coefficients through the two coordinate changes -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.OneFortyFour
open TwoRoots

variable {K : Type*} [Field K] {P Q R F U : Plane K} {e i j : ℕ} {d : ℤ}

theorem swap_entry (P : Plane K) (a b : K) (i j : ℕ) :
    entry (subst (C a*y K) (C b*x K) P) i j = a^j*b^i*entry P j i := by
  rw [entry,entry]
  conv_lhs => rw [P.as_sum,map_sum,coeff_sum]
  conv_rhs => arg 2; rw [P.as_sum,coeff_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have he : subst (C a*y K) (C b*x K) (monomial m (P.coeff m)) =
      monomial (idx (m 1) (m 0)) (a^m 0*b^m 1*P.coeff m) := by
    rw [monomial_pair,monomial_pair,map_mul,map_mul,map_pow,map_pow,subst_x,subst_y,subst_C,
      mul_pow,mul_pow,map_mul,map_mul,map_pow,map_pow,idx_left,idx_right]
    ring
  rw [he,coeff_monomial,coeff_monomial]
  have hm : idx (m 1) (m 0) = idx i j ↔ m = idx j i := by
    rw [idx_eq_iff]
    exact ⟨fun h => exp_ext (by simp [h.2]) (by simp [h.1]),fun h => by simp [h]⟩
  simp only [hm]
  split
  · subst m; rw [idx_left,idx_right]
  · simp

variable (s : Coords K)

theorem tilt4 (h : Bound (dir 4 (-1)) R d)
    (he : (4:ℤ)*j-i = d) (hp : entry R j i ≠ 0) : entry (s.tilt R) i j ≠ 0 := by
  let w := mixed 4 1
  have hx := s.first_bound w 4 (by decide) (by decide) (by decide)
  have hy : Bound w s.second (-1) := (bound_x K w).C_mul (-s.a)
  have ht : face w 4 s.first = C s.t*y K := by
    rw [Coords.first,map_add,map_add,(bound_x K w).face_zero (by decide : w 0 < 4),
      (bound_C _ _).face_zero (by decide : (0:ℤ) < 4),zero_add,add_zero]
    exact ((isWeightedHomogeneous_X K w 1).C_mul s.t).weightedHomogeneousComponent_same
  have hs : face w (-1) s.second = C (-s.a)*x K :=
    ((isWeightedHomogeneous_X K w 0).C_mul (-s.a)).weightedHomogeneousComponent_same
  have hw : wt w (idx i j) = d := by rw [wt_mixed,idx_left,idx_right]; omega
  rw [← entry_face hw,Coords.tilt,h.face_subst hx hy]
  change entry (subst (face w 4 s.first) (face w (-1) s.second) _) _ _ ≠ _
  rw [ht,hs,swap_entry,entry_face (by rw [wt_dir,idx_left,idx_right]; omega :
    wt (dir 4 (-1)) (idx j i) = d)]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ s.tn) (pow_ne_zero _ (neg_ne_zero.mpr s.an))) hp

theorem tilted (h : Zone e F) :
    Bound (mixed 3 1) (s.tilt (rev (12*e) F)) e ∧
    Bound (mixed 4 1) (s.tilt (rev (12*e) F)) (3*e) := by
  have ht : Bound (dir 3 (-1)) (rev (12*e) F) e := by
    have hb := h.high.reverse_slope h.third
    convert hb using 1 <;> first | rfl | omega
  have hu : Bound (dir 4 (-1)) (rev (12*e) F) (3*e) := by
    have hb := h.high.reverse_slope h.fourth
    convert hb using 1 <;> first | rfl | omega
  exact ⟨ht.subst (s.first_bound _ _ (by decide) (by decide) (by decide))
    ((bound_x K _).C_mul (-s.a)),
    hu.subst (s.first_bound _ _ (by decide) (by decide) (by decide))
    ((bound_x K _).C_mul (-s.a))⟩

theorem tilt_start (h : Zone e F) : entry (s.tilt (rev (12*e) F)) (9*e) (3*e) ≠ 0 ∧
    entry (s.tilt (rev (12*e) F)) (5*e) (2*e) ≠ 0 := by
  have ht : Bound (dir 4 (-1)) (rev (12*e) F) (3*e) := by
    convert h.high.reverse_slope h.fourth using 1 <;> first | rfl | omega
  constructor
  · apply tilt4 s ht (by omega)
    rw [rev,h.high.reindex_entry (i := 0) (by omega)]
    exact h.start
  · apply tilt4 s ht (by omega)
    rw [rev,h.high.reindex_entry (i := 5*e) (by omega)]
    exact h.middle

structure Window (e : ℕ) (P : Plane K) : Prop where
  left : Bound (axis 0) P e
  right : Bound (mixed 1 1) P (2*e)
  zero : entry P 0 0 = 0
  low : entry P 0 (2*e) ≠ 0
  high : entry P e (3*e) ≠ 0

theorem finish_face (h : Bound (mixed 3 1) U e)
    (hh : Bound (mixed 4 1) U (3*e)) :
    Bound (mixed 1 1) (s.finish e U) (2*e) ∧
      face (mixed 1 1) (2*e) (s.finish e U) =
        face (mixed 1 1) (2*e) (reindex (mixed 3 1) e 1 U) := by
  let w := mixed 1 1
  have hx := bound_x K w
  have hb : Bound w (reindex (mixed 3 1) e 1 U) (2*e) := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := reindex_hit hm
    have hu := hh _ hd
    rw [wt_mixed,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h d hd)),wt_mixed]
    rw [wt_mixed] at hu
    omega
  have h₁ := hx.C_mul s.u
  have h₂ := (hx.pow 2).C_mul s.L
  have hy : Bound w s.last (w 1) :=
    ((bound_y K w).add (h₁.mono (by decide))).sub (h₂.mono (by decide))
  have ht : face w (w 1) s.last = y K := by
    rw [Coords.last,map_sub,map_add,(isWeightedHomogeneous_X K w 1).weightedHomogeneousComponent_same,
      h₁.face_zero (by decide : w 0 < w 1),h₂.face_zero (by decide : (↑(2:ℕ):ℤ)*w 0 < w 1),
      add_zero,sub_zero]
  refine ⟨hb.subst hx hy,?_⟩
  rw [Coords.finish,hb.face_subst hx hy,ht,
    (isWeightedHomogeneous_X K w 0).weightedHomogeneousComponent_same,subst_id]

theorem window (h : Zone e F) (he : 0 < e)
    (h₀ : Bound (axis 0) (s.finish e (s.tilt (rev (12*e) F))) e) :
    Window e (s.finish e (s.tilt (rev (12*e) F))) := by
  obtain ⟨hp,hq⟩ := tilted s h
  obtain ⟨hr,hf⟩ := finish_face s hp hq
  obtain ⟨ht,hu⟩ := tilt_start s h
  have hw : mixed 3 1 = dir (-1) 3 := by funext i; fin_cases i <;> simp
  refine ⟨h₀,hr,?_,?_,?_⟩
  · have hh := s.constant (s.tilt (rev (12*e) F)) he
    rw [border_coeff] at hh
    exact hh
  · have hh : wt (mixed 1 1) (idx 0 (2*e)) = 2*e := by simp [wt_mixed]
    rw [← entry_face hh,hf,entry_face hh,hw]
    rw [hw] at hp
    rw [hp.dir_entry (by decide) (i := 5*e) (by omega)]
    exact hu
  · have hh : wt (mixed 1 1) (idx e (3*e)) = 2*e := by rw [wt_mixed,idx_left,idx_right]; omega
    rw [← entry_face hh,hf,entry_face hh,hw]
    rw [hw] at hp
    rw [hp.dir_entry (by decide) (i := 9*e) (by omega)]
    exact ht

theorem reduce [CharZero K] [IsAlgClosed K] {H : Plane K} {z : K}
    (h : Branch P Q H z 48 2 3 36 12 4 1 12 3 9) :
    ∃ (T S : Plane K) (u L a c J : K), Window 2 T ∧ Window 3 S ∧ J ≠ 0 ∧
      localJac 2 3 T S = target u L a c J := by
  obtain ⟨s,P₀,Q₀,F,G,J,hp,hq,hn,hF,hG,h₁,h₂,hj⟩ := input h
  have ht := (tilted s h₁).1
  have hu := (tilted s h₂).1
  have hr := s.returns hp hF h₁.high ht
  have hw := s.returns hq hG h₂.high hu
  obtain ⟨d,hv⟩ := s.V0
  exact ⟨_,_,_,_,_,_,_,window s h₁ (by decide) (hr.bound s.W0 hv),
    window s h₂ (by decide) (hw.bound s.W0 hv),mul_ne_zero (neg_ne_zero.mpr hn) s.tn,
    s.finish_jac ht hu (s.tilt_jac hj)⟩

end J2.OneFortyFour
