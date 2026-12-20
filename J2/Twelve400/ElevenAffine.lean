module

public import J2.Twelve400.ElevenRows
public import J2.Residue.Amplitude
public import J2.Crossing.PowerColumn
public import J2.Local.Grid

/-! # The first moment forces an affine remainder in the eleventh power -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

private theorem compress (hg : Grid P 18 11 (-(18*36:ℤ))) :
    ∃ q : K[X], coeffX P 1 = expand K 11 q := by
  refine ⟨_,expand_contract_of_support (by decide) ?_⟩
  intro i hi
  rw [coeffX_coeff] at hi
  have he := hg (idx 1 i) (MvPolynomial.mem_support_iff.mpr hi)
  rw [idx_left,idx_right] at he
  omega

private theorem division (q : K[X]) (d : K) :
    ∃ a b c : K, ∃ T : K[X],
      expand K 11 q = C a+C b*X^11+(X^11-C d)^2*(C c+X^11*T) := by
  obtain ⟨R,hR⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := d)
  obtain ⟨S,hS⟩ := X_sub_C_dvd_sub_C_eval (p := R) (a := d)
  obtain ⟨T,hT⟩ := X_sub_C_dvd_sub_C_eval (p := S) (a := 0)
  have he : q = C (q.eval d-R.eval d*d)+C (R.eval d)*X+
      (X-C d)^2*(C (S.eval 0)+X*T) := by
    rw [map_zero,sub_zero] at hT
    rw [map_sub,map_mul]
    linear_combination hR + (X-C d)*hS + (X-C d)^2*hT
  refine ⟨q.eval d-R.eval d*d,R.eval d,S.eval 0,expand K 11 T,?_⟩
  simpa only [map_add,map_mul,map_pow,map_sub,expand_C,expand_X] using congrArg (expand K 11) he

private theorem simple (h : NoResidue (X*A) (C c*A)) (ha : A ≠ 0) : c = 0 := by
  have h' : Amplitude (X*A) (C c*A) c := by
    refine ⟨C c*A,?_,?_,by simp⟩
    · rw [natDegree_X_mul ha]
      exact Nat.lt_succ_of_le (natDegree_C_mul_le ..)
    rw [natDegree_X_mul ha,Nat.add_sub_cancel,coeff_C_mul,coeff_natDegree,
      leadingCoeff_mul,leadingCoeff_X,one_mul]
  exact h'.unique h.amplitude

private theorem affine (hf : f = X*(X^11-C d)) (hd : f.natDegree = 12)
    (hs : ∃ q, p = expand K 11 q) (hr : NoResidue (f^6) (X*f^4*p)) :
    ∃ a b : K, f^2 ∣ p-(C a+C b*X^11) := by
  obtain ⟨q,rfl⟩ := hs
  obtain ⟨a,b,c,T,he⟩ := division q d
  rw [he] at hr ⊢
  have hl : NoResidue (f^6) (X*f^4*(C a+C b*X^11)) := by
    refine ⟨X*f^4*(C a+C b*X^11),?_,by simp⟩
    rw [natDegree_pow,hd]
    have hb := natDegree_C_mul_le b (X^11)
    rw [natDegree_X_pow] at hb
    have h₁ := natDegree_add_le (C a) (C b*X^11)
    rw [natDegree_C] at h₁
    have h₂ : (X*f^4).natDegree ≤ (X:K[X]).natDegree+(f^4).natDegree := natDegree_mul_le
    rw [natDegree_X,natDegree_pow,hd] at h₂
    have : (X*f^4*(C a+C b*X^11)).natDegree ≤ (X*f^4).natDegree+(C a+C b*X^11).natDegree := natDegree_mul_le
    omega
  let H : K[X] := X^5*(X^11-C d)^6
  have hh : f^6 = X*H := by rw [hf]; unfold H;ring
  have h₀ : NoResidue (X*H) (C c*H) := by
    rw [← hh]
    apply (hr.sub hl).congr
    refine ⟨-X^10*T,?_⟩
    rw [hf];unfold H;ring
  have hn : H ≠ 0 := by
    have hf' : f ≠ 0 := by intro h; rw [h,natDegree_zero] at hd; contradiction
    exact right_ne_zero_of_mul (hh ▸ pow_ne_zero 6 hf' : X*H ≠ 0)
  have hc := simple h₀ hn
  refine ⟨a,b,X^9*T,?_⟩
  rw [hf,hc,map_zero];ring

theorem eleven_affine [CharZero K] (h : Poles.Face 3 4 4 26 12 P Q f J)
    (hz : f.rootMultiplicity 0 = 1) (hf : f = X*(X^11-C d))
    (hg : Grid P 18 11 (-(18*36:ℤ))) (hv : AtIndex P (y K*Q) 36 256 1 0) :
    ∃ a b : K, f^2 ∣ coeffX P 1-(C a+C b*X^11) := by
  have hr := hv.differential (by decide) (by decide) (by rw [h.first,natDegree_pow,h.degree])
  rw [h.first,first_product,border_y,map_mul,border_y,h.second,
    show coeffX (y K) 1 = 0 by
      rw [← vertical_X]; simpa using coeffX_x_vertical (X:K[X]) 0 1] at hr
  apply affine hf h.degree (compress hg)
  rw [show f^6 = (f^3)^2 by ring]
  apply (hr.scale 3).congr
  rw [map_ofNat]
  have he := first h hz
  rw [show X*f^4*coeffX P 1 - 3*(f^3*(X*coeffX Q 1+0*f^4)-coeffX P 1*(X*f^4)) = 0 by
    linear_combination -X*f^3*he]
  exact dvd_zero _

end J2.Twelve400
