module

public import J2.Fourteen23.Moments

/-! # Use a common linear tilt to kill the first two variations of the moments -/

@[expose] public section
noncomputable section
namespace J2.Fourteen23
open Polynomial Poles Residue ThreeSixes TwoRows CommonRow Cluster Moment

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R U V H : Plane K}
    {f g A B D E T W : K[X]} {J z v a b : K} {i j k m n : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

structure Quiet (P Q R : Plane K) (f : K[X]) (J : K) : Prop extends Centered P Q R f J where
  one : AtIndex (angP P) (vertical X*angQ Q) 28 3 1 0
  two : AtIndex (angP P) (vertical (X^2)*angQ Q) 28 3 2 0

omit [CharZero K] [IsAlgClosed K] in
private theorem lowest (ha : X^i ∣ A) (hb : X^j ∣ B) :
    (A*B).coeff (i+j) = A.coeff i*B.coeff j := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  have hh (p : K[X]) (d : ℕ) : (X^d*p).coeff d = p.coeff 0 := by
    simpa using coeff_X_pow_mul p d 0
  rw [mul_mul_mul_comm,← pow_add,hh,hh,hh]
  simp [coeff_zero_eq_eval_zero]

namespace Centered
variable (h : Centered P Q R f J)
include h

theorem second (ht : Mark P (y K*Q) 40 g) (hz : g.coeff 11 = 0) : Quiet P Q R f J := by
  obtain ⟨C,hc⟩ := h.marks 2
  let A := slice R 39
  have ha : Mark P Q 40 A := TwoRows.mark h.full.table
  have ha' : Mark P (y K^0*Q) 40 A := by simpa using ha
  have hb : Mark P (y K^1*Q) 40 g := by simpa using ht
  have h₀ : (A*C-g*g).coeff 22 = 0 := by
    by_contra hh
    exact zero h.full h.heavy ⟨A,g,C,ha,ht,by simpa [sq,mul_assoc] using hc,hh⟩
  have he : A.coeff 10*C.coeff 12-g.coeff 11*g.coeff 11 = 0 := by
    rw [← lowest (h.early ha' (by decide)) (h.early hc (by decide)),
      ← lowest (h.early hb (by decide)) (h.early hb (by decide))]
    exact (coeff_sub _ _ _).symm.trans h₀
  rw [hz,zero_mul,sub_zero] at he
  have he' := (mul_eq_zero.mp he).resolve_left (h.base ha)
  have h₁ := h.next hb (by decide : 11 ≤ 14) (k := 1) rfl
  have h₂ := h.next hc (by decide : 12 ≤ 14) (k := 2) rfl
  rw [pow_one,hz] at h₁
  rw [he'] at h₂
  exact ⟨h,h₁,h₂⟩

theorem quiet : ∃ U V W, Quiet U V W f J := by
  obtain ⟨B,hb⟩ := h.marks 1
  rw [pow_one] at hb
  have ha := TwoRows.mark h.full.table
  let a := B.coeff 11/(slice R 39).coeff 10
  have ht := ha.next hb (by decide) (-(C a*X))
  have hm : Moment.move (-(C a*X)) = tilt a := by
    rw [Moment.move,tilt,show moveY (-(C a*X)) = shiftY 1 a by simp [moveY,shiftY]]
  rw [hm] at ht
  refine ⟨_,_,_,(h.move a).second ht ?_⟩
  rw [coeff_add,neg_mul,coeff_neg,mul_assoc,coeff_C_mul,coeff_X_mul]
  rw [show a*(slice R 39).coeff 10 = B.coeff 11 from div_mul_cancel₀ _ (h.base ha),add_neg_cancel]

end Centered

/-- The local branch used after the two tested moments have been isolated.
It applies also to a column with a nonconstant leading coefficient. -/
structure Local (P Q : Plane K) (f : K[X]) (J : K) : Prop where
  full : Face 2 3 10 4 20 P Q f J
  root : f.rootMultiplicity 0 = 14
  other : ∀ t, t ≠ 0 → f.rootMultiplicity t ≤ 2
  src : SourceRow P Q

theorem Local.tied (h : Local P Q f J) : Tie P Q 2 3 14 2 3 := by
  have hh : Heavy P Q f J 0 := ⟨h.full,h.root,h.other⟩
  simpa [center] using hh.tie

omit [CharZero K] [IsAlgClosed K] in
theorem Centered.localData (h : Centered P Q R f J) : Local P Q f J :=
  ⟨h.full.toFace,h.root,h.other,h.src⟩

structure LocalQuiet (P Q : Plane K) (f : K[X]) (J : K) : Prop extends Local P Q f J where
  one : AtIndex (angP P) (vertical X*angQ Q) 28 3 1 0
  two : AtIndex (angP P) (vertical (X^2)*angQ Q) 28 3 2 0

omit [CharZero K] [IsAlgClosed K] in
theorem Quiet.localQuiet (h : Quiet P Q R f J) : LocalQuiet P Q f J :=
  ⟨h.localData,h.one,h.two⟩

end J2.Fourteen23
