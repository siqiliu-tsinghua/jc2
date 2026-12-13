module

public import J2.Residue.Polynomial
public import J2.Residue.Weight
public import J2.Residue.Shifts

/-! # Extracting the whole residue coefficient from one cluster

The total mass of the other clusters can be used at once if it is
small enough for the global weight inequality.
-/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q : Plane K} {W : Polynomial K} {E F k m l i N : ℕ} {c : ℤ}

theorem Poly.concentrate (h : Poly P Q m W) (hk : 0 < k) (hl : 0 < l)
    (hm : k+l = m) (ho : (border P).rootMultiplicity 0 = k)
    (hs : Source P Q E F c) (hc : c*l ≤ E)
    (hw : ((E:ℤ)+i-F)*l < E) (hi : i+2*E < N) : Value P Q k N i (W.coeff i) := by
  subst m
  obtain ⟨T,R,ht,hb,he⟩ := h.jet (by omega) (show 0 < N by omega)
  have ha := ht.monic.border_monic
  rw [hb] at ha
  obtain ⟨f,hf,hn⟩ := order_factor ha.ne_zero 0
  rw [ho,map_zero,sub_zero] at hf
  have hf' : f.Monic := (monic_X_pow k).of_mul_monic_left (hf ▸ ha)
  have hd := ht.monic.border_degree
  rw [hb,hf,natDegree_mul (monic_X_pow k).ne_zero hf'.ne_zero,natDegree_X_pow] at hd
  have hcop := coprime_linear hn
  rw [map_zero,sub_zero] at hcop
  obtain ⟨B₁,B₂,R₁,R₂,h₁,h₂,e₁,_,hx⟩ := ht.split hk hl (monic_X_pow _) (natDegree_X_pow _)
    hf' (by omega) (hb.trans hf) hcop.pow_left (show i < N by omega)
  have hz : entry R₂ i (l-1) = 0 := by
    by_contra hn
    exact hw.not_ge (h₂.global_weight hl hi hn hs hc)
  rw [hz,add_zero] at hx
  exact ⟨B₁,R₁,h₁,e₁,hx.symm.trans (he _ (by omega))⟩

end J2.Residue
