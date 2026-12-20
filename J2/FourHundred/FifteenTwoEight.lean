module

public import J2.FourHundred.QuarticOrbitLayer
import J2.FourteenSix.Gap
import J2.FourteenSix.Child
import J2.Poles.JetGap

/-! # The first moment at an eightfold child of the order-fifteen root -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenTwo
open QuarticOrbit
open Polynomial Residue Poles Cluster
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w : K}
  {i j l k m n p q d N : ℕ}

omit [IsAlgClosed K] in
theorem signal (h : Chart P Q 2 5 5 2 8) (t : Tie P Q 2 5 8 3 5)
    (hv : Value (P^2) (y K^1*Q) 32 128 6 0) : False := by
  obtain ⟨J,hJ,e⟩ := h.monic_end t (δ:=1) rfl (by decide) rfl (by decide) (by decide) h.kp
  rw [pow_one] at hv
  obtain ⟨R,hd,hr,hdiv⟩ := hv.weighted_power_leading (p := 2) (m := 16) (by decide)
    t.ap t.bp t.first t.second (MomentLead.y K _ _) rfl (by decide)
      (h.first.column_degree t.ap t.bp t.first)
  have ha : initialCol P 3 5 16 ≠ 0 := fun hz => by
    have he : (initialCol P 3 5 16).natDegree = 16 := h.first.column_degree t.ap t.bp t.first
    rw [hz,natDegree_zero] at he; contradiction
  have hb : initialCol Q 3 5 40 ≠ 0 := fun hz => by
    have he : (initialCol Q 3 5 40).natDegree = 40 := h.second.column_degree t.ap t.bp t.second
    rw [hz,natDegree_zero] at he; contradiction
  obtain ⟨T,hT,ht,hU⟩ := GD.unit_remainder (pow_ne_zero 2 ha)
    (mul_ne_zero X_ne_zero hb) hd (hr.trans (zero_mul _)) (by simpa only [pow_one] using hdiv)
  have ua (A : K[X]) : GD.unitLeading (A^2) = GD.unitLeading A ^ 2 := by
    rw [GD.unitLeading,GD.unitLeading,leadingCoeff_pow,← inv_pow,map_pow,mul_pow]
  have ub (B : K[X]) : GD.unitLeading (X*B) = X*GD.unitLeading B := by
    rw [GD.unitLeading,GD.unitLeading,leadingCoeff_mul,leadingCoeff_X,one_mul]; ring
  rw [ua,ub] at hU
  exact FourteenSix.obstruction e hJ hT ht hU

theorem octuple (h : Chart P Q 2 5 5 2 8) :
    ∃ U V, Shifts 2 5 2 8 P Q U V ∧ Chart U V 2 5 5 2 8 ∧ Tie U V 2 5 8 3 5 :=
  h.forced (by decide +kernel) (by decide) rfl

theorem low (h : Chart P Q 2 5 5 2 8) (hi : i < 6)
    (hv : Value (P^2) (G*Q) 32 128 i v) : v = 0 := by
  obtain ⟨U,V,path,_,t⟩ := octuple h
  obtain ⟨α,T,hg⟩ := path.carry_powers
  have u := hg 2 1 (G:=G) (m:=32) (N:=128) (i:=i) (v:=v)
    (by decide) (by rwa [pow_one])
  rw [pow_one] at u
  exact lower (by decide) t.ap t.bp (t.first.inward_power 2) t.second
    (p:=0) (G:=_) (by simpa only [pow_zero,one_mul] using u) (by omega) (by decide)

theorem octuple_linear (h : Chart P Q 2 5 5 2 8) (hi : 0 < i) (hi' : i ≤ 6)
    (hp : Before (P^2) Q 32 128 i 1)
    (hv : Value (P^2) (y K^1*Q) 32 128 i v) : v = 0 ↔ i < 6 := by
  obtain ⟨U,V,path,g,t⟩ := octuple h
  have u := hp.along (by omega) hi (by decide) path le_rfl le_rfl hv
  constructor
  · rintro rfl
    by_contra! hn
    obtain rfl : i = 6 := by omega
    exact signal g t u
  · intro hlt
    exact lower (by decide) t.ap t.bp (t.first.inward_power 2) t.second
      (p:=1) (G:=1) (by rwa [mul_one]) (by omega) (by decide)

end J2.FourHundred.FifteenTwo
