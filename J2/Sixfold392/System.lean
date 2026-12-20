module

public import J2.Sixfold392.Rest

/-! # An exact equation for the two remainders -/

@[expose] public section
noncomputable section
namespace J2.Sixfold392
open MvPolynomial Residue OneForty Sixfold
open scoped Classical

variable {K : Type*} [Field K]
    {P Q U V H G R T : Plane K} {f g : Polynomial K}
    {a b c d J z w t u v α β : K} {e i j k l m n r : ℕ}

open Sixfold.Last

def coupled (V R S : Plane K) :=
  localJac 24 28 (V^6+R) S + 7*R*localJac 24 4 R V

structure System (R S : Plane K) (a b c d t : K) : Prop where
  an : a ≠ 0
  left : Band R 6 d a b c
  right : Band S 7 d a b c
  rp : x K^5 ∣ R
  sp : x K^5 ∣ S
  source : ∃ L A B m n : K, L ≠ 0 ∧ A ≠ 0 ∧
    coupled (quad a b c d t) R S =
      C L*(x K^49+C B*x K^48+C A*(x K^38*drift m n d^2))

theorem Row.normalize (h : Row P e d)
    (hs : Bound (inward 19 6) (stem a b c w P) (-((↑(19:ℕ):ℤ)*e)))
    (hb : border P = Polynomial.C z*(Polynomial.X*(Polynomial.X-Polynomial.C a))^e)
    (hz : z ≠ 0) :
    Wedge (C z⁻¹*P) e d a b c w ∧ Bound (dir 1 2) (C z⁻¹*P) (↑(2*(2*e):ℕ)) ∧
      border (C z⁻¹*P) = (Polynomial.X*(Polynomial.X-Polynomial.C a))^e := by
  have hw : Wedge P e d a b c w := ⟨h.deep.mono (by omega),hs⟩
  exact ⟨hw.scale _,(h.high.C_mul _).mono (by omega),
    by rw [map_mul,border_C,hb,← mul_assoc,← map_mul,inv_mul_cancel₀ hz,map_one,one_mul]⟩

theorem Table.system [CharZero K] [IsAlgClosed K] (h : Table P Q d) :
    ∃ R S : Plane K, ∃ a b c t : K, System R S a b c d t := by
  obtain ⟨a,z,v,ha,hz,hv,hp,hq,sp,sq⟩ := h.root
  obtain ⟨b,c,w,hw⟩ := h.reach sp sq
  obtain ⟨p₁,p₂,p₃⟩ := h.left.normalize hw.1 hp hz
  obtain ⟨q₁,q₂,q₃⟩ := h.right.normalize hw.2 hq hv
  have he := balance ha p₁ p₂ p₃
  subst w
  let F := C z⁻¹*P
  let G := C v⁻¹*Q
  have hf : Band F 6 d a b c := ⟨p₁,p₂⟩
  have hg : Band G 7 d a b c := ⟨q₁,q₂⟩
  obtain ⟨t,ht⟩ := hf.trim ha p₃
  let V := quad a b c d t
  obtain ⟨s,hs,hd⟩ := hf.clear hg ha p₃ q₃ ht
  obtain ⟨L,A,B,m,n,hl,hn,hj⟩ := h.eqn
  refine ⟨F-V^6,rest F G V s,a,b,c,t,ha,hf.sub (band_quad.pow 6),hs,ht,hd,
    6*z⁻¹*v⁻¹*L,A,B,m,n,by exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) (inv_ne_zero hz)) (inv_ne_zero hv)) hl,hn,?_⟩
  change coupled V _ _ = _
  rw [coupled,add_sub_cancel,jac_rest]
  unfold F G
  rw [localJac_C_mul,localJac_swap,localJac_C_mul,localJac_swap 28 24,hj,
    map_mul,map_mul,map_mul,map_ofNat]
  ring


end J2.Sixfold392
