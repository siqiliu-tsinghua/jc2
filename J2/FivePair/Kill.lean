module

public import J2.FivePair.Weights

/-! # Killing a potential reverse pole after the first zoom -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

variable [CharZero K] [IsAlgClosed K] {q : ℕ} {u₀ : ℤ}

theorem small (h : Piece P (G*Q) B R E N) (hs : Source P Q (2*E) (2*F) u₀) (hc : u₀ ≤ 0)
    (he : 0 < E) (hq : E+q = F) (hi : i ≤ 1) (hn : 4*E+2*F+20 ≤ N)
    (hb : border B = X^E) (hp : Bound (inward 1 1) P (-(E:ℤ)))
    (hw : zoom 1 1 G = x K^1*W)
    (ha : ∀ z : K, (initialCol P 1 1 E).natDegree = E → 0 < E →
      (initialCol P 1 1 E).rootMultiplicity z = E → (border W).eval z = 0) :
    entry R (2*q+i+2) (E-1) = 0 := by
  apply h.after_weight he hb hs hc (by omega) hp hw (j := 2*F-E+i)
    (M := 2*E+2*F+10) (by omega) (by omega) (by omega)
  have hh : (initialCol P 1 1 E).natDegree = E :=
    (h.starts he hb (by omega)).column_degree (by decide) (by decide) (by simpa)
  rw [show 2*E-E = E by omega]
  exact .inr ⟨by omega,fun z => ⟨(order_le_degree _ _).trans_eq hh,ha z hh he⟩⟩

theorem large (h : Piece P (G*Q) B R (2*E) N) (hs : Source P Q (2*E) (2*F) u₀)
    (hc : u₀ ≤ 0) (he : 0 < E) (hq : E+q = F) (hi : i ≤ 1) (hn : 4*E+2*F+20 ≤ N)
    (hb : border B = X^(2*E)) (hp : Half P E a)
    (hw : zoom 1 2 G = x K^(i+2)*W) (ha : ∀ z : K, z^2 = a → (border W).eval z = 0) :
    entry R (2*q+i+2) (2*E-1) = 0 := by
  have hk : 0 < 2*E := by omega
  have hp' : Bound (inward (↑(1:ℕ)) (↑(2:ℕ))) P (-((↑(1:ℕ):ℤ)*↑(2*E:ℕ))) := by
    simpa using hp.1
  have hv := h.zoom hk hb (by decide : 0 < 1) (by decide : 0 < 2) hp'
    (l := i+2+(6*E+4*q+8)) (by omega)
  rw [map_mul,hw,mul_assoc] at hv
  obtain ⟨T,hT,he'⟩ := hv.unpad
  let l := 4*q+i+1+2*E
  have hl : 2*(2*q+i+2)+1*(2*E-1) = l+(i+2) := by unfold l; omega
  rw [← entry_zoom 1 (by decide : 0 < 2),he',hl,entry_pad]
  by_contra hne
  have ht := hs.change (by omega) (by omega : 1*(2*E) ≤ 2*(2*E)) hp'
  obtain ⟨z,k,hz⟩ := hT.weighted_pole hk (by unfold l; omega) hne ht (by omega)
  have ho := hz.order
  change (initialCol P 1 2 (2*E)).rootMultiplicity z = k at ho
  obtain ⟨hu,hv⟩ := hp.2 z
  rw [ho] at hu hv
  have hh := hz.weight
  have ht' : (↑(2*(2*E)-1*(2*E):ℕ):ℤ)+l-↑(2*(2*F):ℕ) ≤ 2 := by unfold l; omega
  have hw' := mul_le_mul_of_nonneg_right ht' (Int.natCast_nonneg k)
  exact hz.exclude_equal (by omega) (by omega) (ha z (hv (by omega)))

end J2.FivePair
