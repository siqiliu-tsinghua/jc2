module

public import J2.Path.Witness

/-! # The inherited step also bounds the last abscissa on the opposite side

Test the actual translated polynomial at a slope steeper than the proposed
opposite face. A positive weight is a multiple of the inherited step.
When both bounds meet, the monomial lies on the horizontal axis.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Opposite Sieve

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H F : Plane K} {z a : K}
  {r s g A b M B u v D c k p j w d i l : ℕ} {path : Route}

theorem RouteProof.inherit_step {x y : Vertex} {t : List (Vertex × List ℕ)}
    (e : RouteProof P Q r s g x y t)
    (hx : 0 < x.u) (hd : Inherited P r x.u x.v x.step) :
    Inherited P r y.u y.v y.step := by
  induction e with
  | refl => exact hd
  | cons e _ ih =>
    cases e with
    | step side _ _ angle =>
      apply ih side.toSegment.up'
      have h' := side.toRising.inherit_step side.minimal side.degrees.left_pos
        side.above side.weight side.dp
      rw [← side.source] at h'
      exact hd.join hx angle h'

theorem Routed.inherited (h : Routed P Q H z r s A b M B u v D c k path) :
    ∃ i j, Inherited P r i j path.step := by
  obtain ⟨i,j,e⟩ := h.legs
  exact ⟨i,j,e.inherit_step (show 0 < u by exact_mod_cast h.crossing.up) h.inherit_step⟩

def Opposite.Label.axisTest (d : ℕ) (m : Label) :=
  decide (m.p*d ≤ m.w ∧ (m.p*d = m.w → m.e = 0))

omit [IsAlgClosed K] in
theorem Inherited.axis (h : Inherited P r i l d)
    (o : Branch P Q H z g r s M B u v D c k) (e : Opposite.Edge P Q F r s A b p j w a) :
    p*d ≤ w ∧ (p*d = w → (row F).rootMultiplicity 0 = 0) := by
  let t := dir 1 (-((j:ℤ)+1))
  have ht : 0 < t 0 := by simp [t]
  obtain ⟨x,hp⟩ := top_exists t e.first.nonzero
  obtain ⟨y,hq⟩ := top_exists t e.second.nonzero
  have b' := shift_branch o a
  have hk := b'.minimal
  have hd := b'.degrees
  have hr := hd.left_pos
  obtain ⟨n,hn,hx,_⟩ := split_coprime_weight hr hd.coprime
    (ht.trans_le (hk.keller.axis_le hk.bad hp.bound _ ht))
    (hk.keller.ratio hk.bad hp hq ht hd.right_pos hd.ratio)
  have hdn : d ∣ n := by
    apply h a (.inr ⟨ht,by simp [t]⟩) hp (scales_max t)
    rw [(top_of_homogeneous (homogeneous_face t x (shift a P)) hp.ne).weightMax,hx,Nat.cast_mul]
  obtain ⟨m,hm,he⟩ := hp.realized
  have hb := e.first.bound _ hm
  have h₁ : (r:ℤ)*(p*d:ℕ) ≤ x*p := by
    rw [hx,Nat.cast_mul,mul_assoc,mul_comm (n:ℤ)]
    exact_mod_cast Nat.mul_le_mul_left r (Nat.mul_le_mul_left p (Nat.le_of_dvd hn hdn))
  have h₂ : x*p + (m 1:ℤ) ≤ wt (reverseDir p j) m := by
    rw [← he,reverseDir,wt_dir,wt_dir]
    have h₃ : (0:ℤ) ≤ m 1 * ((j:ℤ)+1) * ((p:ℤ)-1) :=
      mul_nonneg (by positivity) (by have := e.pp; omega)
    linear_combination h₃
  have h₃ := (le_add_of_nonneg_right (Int.natCast_nonneg (m 1)) (a := x*p)).trans h₂
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hr
    have h₄ := h₁.trans (h₃.trans hb)
    rw [← Nat.cast_mul] at h₄
    exact_mod_cast h₄
  intro hpd
  rw [hpd,← Nat.cast_mul] at h₁
  have h₄ := h₁.trans h₃
  have hy : m 1 = 0 := by omega
  have hm' := mem_face_iff.mpr ⟨hm,hb.antisymm h₄⟩
  have hn' := profile_mem (homogeneous_face _ _ _) (by decide : (1 : Fin 2) ≠ 0)
    (by simp [reverseDir,e.pp.ne']) hm'
  obtain ⟨α,β,_,_,hα,_⟩ := e.powers
  change (col _).coeff (m 1) ≠ 0 at hn'
  rw [hy,Polynomial.coeff_zero_eq_eval_zero,hα,map_mul,map_pow,col_C,col_flip,
    Polynomial.eval_mul,Polynomial.eval_pow] at hn'
  apply Polynomial.rootMultiplicity_eq_zero
  intro hz
  rw [show (row F).eval 0 = 0 from hz,zero_pow hr.ne',mul_zero] at hn'
  exact hn' rfl

theorem Routed.axis (h : Routed P Q H z r s A b M B u v D c k path) :
    ∃ m ∈ Opposite.marks A b path.step 1, m.axisTest path.step = true := by
  obtain ⟨i,j,hi⟩ := h.inherited
  obtain ⟨F,a,G,p,t,w,e,_,hm⟩ := h.reverse
  exact ⟨_,hm,decide_eq_true (hi.axis h.toBranch e)⟩

end J2
