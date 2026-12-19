module

public import J2.ThreeEightyFour.TriadDefect

/-! # Matching all eight columns to the same infinitesimal translation -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Triad
open Polynomial GD Poles Residue LightJet

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R S U V T : Plane K} {A B f g : K[X]} {i j k n m : ℕ} {z w J a b c d u v : K}

namespace Packet
omit [IsAlgClosed K]
variable {p : Place K} {t : Packet K n}

/-- The coefficient of W² is a single multiple of the derivative
coefficient of the odd column, at the chosen horizontal point. -/
def Fits (a v : K) : {n : ℕ} → Packet K n → Prop
  | _, .start _ => True
  | _, @step _ _ n t _ _ r l _ =>
    t.Fits a v ∧ r = v*((2*n+1:ℕ):K)*l.eval a

omit [CharZero K] in
theorem split (ha : ∀ i, 2*n ≤ i → A.coeff i = 0) (hd : d ≠ 0)
    (he : C d*A+C c*X^(2*n) = 0) : A = 0 ∧ c = 0 := by
  have h := congrArg (fun B : K[X] => B.coeff (2*n)) he
  simp [ha _ le_rfl] at h
  rw [h,map_zero,zero_mul,add_zero] at he
  exact ⟨(mul_eq_zero.mp he).resolve_left (C_ne_zero.mpr hd),h⟩

theorem read (h : Anchor p b d u g) (f : K[X]) (v : K) (t : Packet K n) :
    ∃ A, p.Defect (t.expand b u f g) (6*(n:ℤ)-3) v A ∧
      (∀ i, 2*n ≤ i → A.coeff i = 0) ∧
      (A = 0 → t.Fits p.a ((v*p.speed d-p.bend d f)/(d^6*p.z^2))) := by
  induction t with
  | start c =>
    refine ⟨0,⟨_,_,(p.trace_C c).lower (by decide),by simp⟩,by simp,fun _ => trivial⟩
  | @step n t c e r l hl ih =>
    obtain ⟨A,ha,hb,hc⟩ := ih
    have hx := Place.advance (f := f) h c e r l ha
    rw [show 6*(((n+1:ℕ):ℤ))-3 = 6*n+3 by omega]
    refine ⟨_,hx,?_,?_⟩
    · intro i hi
      rw [coeff_add,coeff_C_mul_X_pow,coeff_C_mul,hb i (by omega),mul_zero,zero_add]
      split <;> first | rfl | omega
    intro he
    obtain ⟨hh,hz⟩ := split hb h.dn he
    refine ⟨hc hh,?_⟩
    have hv : p.speed d ≠ 0 := by
      unfold Place.speed
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h.dn)) (pow_ne_zero _ h.zn)
    have heq := (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hv)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff
      (mul_ne_zero (pow_ne_zero _ h.dn) (pow_ne_zero _ h.zn))]
    linear_combination heq

theorem fits (h : Anchor p b d u g) (hc : Corner P p) {T : Packet K 8}
    (ht : along (base b)^8*P = T.expand b u f g) : ∃ v : K, T.Fits p.a v := by
  obtain ⟨A,v,hA⟩ := hc.scaled h.root
  rw [ht] at hA
  obtain ⟨B,hb,_,hs⟩ := read h f v T
  exact ⟨_,hs (hb.unique ⟨_,_,hA,sub_self _⟩)⟩

end Packet

end J2.ThreeEightyFour.Triad
