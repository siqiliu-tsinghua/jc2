module

public import J2.OneNinetyTwo.Quartet

/-! # Comparing the two quartets by the residues of Q/P and P³/Q -/

@[expose] public section
noncomputable section
namespace J2.OneNinetyTwo
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q : Plane K} {f : Polynomial K}
    {a J z p q : K} {m γ : ℕ}

def base (a : K) : Polynomial K := (X-C 0)^4*(X-C a)^4

theorem base_monic (a : K) : (base a).Monic :=
  ((monic_X_sub_C _).pow _).mul ((monic_X_sub_C _).pow _)

theorem base_deg (a : K) : (base a).natDegree = 8 := by
  rw [base,Monic.natDegree_mul ((monic_X_sub_C _).pow _) ((monic_X_sub_C _).pow _)]
  simp

theorem monic_of_border (hp : Bound (dir 1 ↑γ) P (m*↑γ)) (hγ : 0 < γ)
    (h : (border P).Monic) (hd : (border P).natDegree = m) : MonicY P m := by
  refine ⟨hp.axis_of_level (by omega),?_⟩
  rw [hp.slice_corner,← hd,coeff_natDegree,h.leadingCoeff,map_one]

structure Pair (P Q : Plane K) (a J : K) : Prop where
  nz : a ≠ 0
  jn : J ≠ 0
  first : border P = base a^3
  second : border Q = base a^4
  hp : Bound (dir 1 ↑(8:ℕ)) P (↑(24:ℕ)*↑(8:ℕ))
  hq : Bound (dir 1 ↑(8:ℕ)) Q (↑(32:ℕ)*↑(8:ℕ))
  source : localJac 48 64 P Q = MvPolynomial.C J*x K^106

namespace Pair
variable (h : Pair P Q a J)
include h

theorem away :
    Chart (center a P) (center a Q) 3 4 16 6 4 ∧
    localJac 48 64 (center a P) (center a Q) = MvPolynomial.C J*x K^106 := by
  classical
  have hs : (base a).rootMultiplicity a = 4 := by
    rw [base,rootMultiplicity_mul (base_monic a).ne_zero,
      rootMultiplicity_eq_zero (by simp [IsRoot,h.nz]),zero_add,order_pow (X_sub_C_ne_zero _),
      rootMultiplicity_X_sub_C,ite_eq_left rfl,Nat.mul_one]
  have hn := mt (comp_X_add_C_eq_zero_iff (t := a)).mp (base_monic a).ne_zero
  have ho : ((base a).comp (X+C a)).rootMultiplicity 0 = 4 := by
    rw [order_comp (base_monic a).ne_zero (by simp),eval_add,eval_X,eval_C,zero_add,hs]
  have hj : localJac 48 64 (center a P) (center a Q) = MvPolynomial.C J*x K^106 := by
    rw [center,localJac_subst_y,h.source]; simp [y]
  refine ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,
    Double.Column.starts ?_ hn ho,Double.Column.starts ?_ hn ho,J,h.jn,hj⟩,hj⟩
  · rw [border_center,h.first,pow_comp]
  · rw [border_center,h.second,pow_comp]

variable [CharZero K] [IsAlgClosed K]

theorem vanish : AtIndex P Q 24 300 20 0 ∧ AtIndex Q (P^3) 32 300 83 0 := by
  have hs : Source P Q 48 64 6 := ⟨J,h.source⟩
  have hm := monic_of_border h.hp (by decide) (by rw [h.first]; exact (base_monic a).pow 3)
    (by rw [h.first,natDegree_pow,base_deg])
  have hn := monic_of_border h.hq (by decide) (by rw [h.second]; exact (base_monic a).pow 4)
    (by rw [h.second,natDegree_pow,base_deg])
  obtain ⟨R,hR⟩ := table hm (by decide) (by decide) h.hp h.hq
  obtain ⟨S,hS⟩ := table hn (by decide) (by decide) h.hq h.hp
  constructor
  · simpa only [pow_one] using hR.power_vanish (p := 1) (i := 20) (j := 52)
      (G := 144) (H := 192) (by decide) (by decide) hs (by decide) rfl rfl
      (by decide) (by decide) (by decide) 300
  · exact hS.power_vanish (p := 3) (i := 83) (j := 245) (G := 192) (H := 144)
      (by decide) (by decide) hs.swap (by decide) rfl rfl (by decide) (by decide) (by decide) 300

theorem cancel (hp : Bound (inward 3 1) P (-36)) (hq : Bound (inward 3 1) Q (-48))
    (hf : f ≠ 0) (hd : f.natDegree = 4) (hz : f.rootMultiplicity z = 3)
    (he : border (focus 3 1 12 P) = C p*f^3) (hg : border (focus 3 1 16 Q) = C q*f^4) :
    False := by
  obtain ⟨x,y⟩ := h.vanish
  obtain ⟨v,u,hv,hu,h₁⟩ := x.split (k := 12) (l := 12) (by decide) (by decide)
    (by decide) one_ne_zero h.nz.symm (by rw [h.first,base,mul_pow,← pow_mul,← pow_mul,map_one,one_mul])
  obtain ⟨w,t,hw,ht,h₂⟩ := y.split (k := 16) (l := 16) (by decide) (by decide)
    (by decide) one_ne_zero h.nz.symm (by rw [h.second,base,mul_pow,← pow_mul,← pow_mul,map_one,one_mul])
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  rw [map_pow] at hw ht
  have h₀ : base a = (X-C 0)^4*(X-C a)^4 := rfl
  have hn : ((X-C a)^4).eval 0 ≠ 0 := by simp [h.nz]
  have hL := integral hp hq hf hd hz he hg hn (by
    rw [← show center (0:K) P = P by rw [hc]; rfl]
    exact centered_top h.first h₀) (by
    rw [← show center (0:K) Q = Q by rw [hc]; rfl]
    exact centered_top h.second h₀) h.jn h.source (by rw [hc] at hv; exact hv) (by rw [hc] at hw; exact hw)
  have hb : base a = (X-C a)^4*(X-C 0)^4 := mul_comm _ _
  have hn' : ((X-C (0:K))^4).eval a ≠ 0 := by simp [h.nz]
  obtain ⟨g,hj⟩ := h.away
  have hR := other g hn' (centered_top h.first hb) (centered_top h.second hb) h.jn hj hu ht
  have hv' : u = -v := eq_neg_of_add_eq_zero_right h₁.symm
  have hw' : t = -w := eq_neg_of_add_eq_zero_right h₂.symm
  rw [hv',hw'] at hR
  exact hR.elim (fun e => hL.ne h.jn (neg_eq_zero.mp e)) (hL.opposite h.jn)

end Pair
end J2.OneNinetyTwo
