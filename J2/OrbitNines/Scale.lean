module

public import J2.Cover.Cyclic
public import J2.Poles.Forced
public import J2.Poles.Translate

/-! # The same linear shear at all three conjugate ninth-order points -/

@[expose] public section
noncomputable section
namespace J2.OrbitNines
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R H U V G D : Plane K}
    {u v a b z w t J : K} {f g A B T : K[X]}
    {m n i j l k r s d E : ℕ}
open scoped Classical

private theorem moved (p : Wide (front P m r s)) (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) :
    Wide (front (J2.dilate a b t P) m r s) := by
  have hh : (front P m r s).support ⊆ (front (J2.dilate a b t P) m r s).support := by
    intro x hx
    obtain ⟨hp,he⟩ := mem_face_iff.mp hx
    refine mem_face_iff.mpr ⟨?_,he⟩
    rw [MvPolynomial.mem_support_iff,← idx_eta x]
    change entry _ _ _ ≠ 0
    rw [entry_dilate]
    exact mul_ne_zero (mul_ne_zero ht (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)))
      (by rw [entry,idx_eta]; exact MvPolynomial.mem_support_iff.mp hp)
  obtain ⟨x,hx,y,hy,hne⟩ := p
  exact ⟨_,hh hx,_,hh hy,hne⟩

theorem rotate (h : Tie P Q r s k m n)
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    Tie (J2.dilate a b u P) (J2.dilate a b v Q) r s k m n :=
  ⟨h.ap,h.bp,h.coprime,h.first.dilate _ _ _,h.second.dilate _ _ _,
    h.wide.imp (fun hw => moved hw ha hb hu) (fun hw => moved hw ha hb hv)⟩

/-- For angular depth at most two all translations combine into a
single linear shear. -/
theorem linear [CharZero K] {c : ℕ} (path : Shifts r s c k P Q U V)
    (h : Tie U V r s k m n) (hl : m ≤ 2*n) :
    ∃ t, U = subst (x K) (shiftY 1 t) P ∧ V = subst (x K) (shiftY 1 t) Q := by
  induction path generalizing m n with
  | refl => exact ⟨0,by simp [shiftY],by simp [shiftY]⟩
  | @push U V H i z path g _ q hz ih =>
    have hi := q.after g hz h
    have hh : i < 2 := Nat.lt_of_mul_lt_mul_left (hi.trans_le (hl.trans_eq (mul_comm 2 n)))
    have := g.ap
    have he : i = 1 := by omega
    subst i
    obtain ⟨a,rfl,rfl⟩ := ih g (by decide)
    have hc (W : Plane K) : subst (x K) (shiftY 1 z) (subst (x K) (shiftY 1 a) W) =
        subst (x K) (shiftY 1 (z+a)) W := by
      simp [subst_subst,shiftY,add_mul,add_assoc]
    exact ⟨z+a,hc _,hc _⟩

theorem character (h : Cover.Character 7 3 E P) (z : K) :
    Cover.Character 7 3 E (subst (x K) (shiftY 1 z) P) := by
  intro a ha
  have eq := congrArg (subst (x K) (shiftY 1 z)) (h a ha)
  rw [Cover.unity ha (by decide : 7 ≡ 1 [MOD 3]),pow_one] at eq ⊢
  simp only [J2.dilate,map_mul,subst_C,subst_subst,subst_x,subst_y,shiftY,pow_one,map_add] at eq ⊢
  rw [show MvPolynomial.C a*y K + MvPolynomial.C z*(MvPolynomial.C a*x K) =
    MvPolynomial.C a*(y K+MvPolynomial.C z*x K) by ring]
  exact eq

theorem at_cube (hp : Cover.Character 7 3 28 P) (hq : Cover.Character 7 3 42 Q)
    (h : Tie (center z P) (center z Q) 2 3 9 3 2) (hz : z ≠ 0) (hw : w^3 = z^3) :
    Tie (center w P) (center w Q) 2 3 9 3 2 := by
  let t := z/w
  have hn : w ≠ 0 := by rintro rfl; exact pow_ne_zero 3 hz (by rw [← hw]; simp)
  have ht : t^3 = 1 := by rw [show t = z/w from rfl,div_pow,hw,div_self (pow_ne_zero _ hz)]
  have he : t^7*w = z := by
    rw [Cover.unity ht (by decide : 7 ≡ 1 [MOD 3]),pow_one,div_mul_cancel₀ _ hn]
  have hx : t ≠ 0 := div_ne_zero hz hn
  rw [← he] at h
  have hh := rotate h hx (pow_ne_zero 7 hx) (inv_ne_zero (pow_ne_zero 28 hx))
    (inv_ne_zero (pow_ne_zero 42 hx))
  rw [scale_center,scale_center,hp t ht,hq t ht] at hh
  exact hh

end J2.OrbitNines
