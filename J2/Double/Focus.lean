module

public import J2.Double.Strip

/-! # Separating a heavy pole on a direct column -/

@[expose] public section
noncomputable section
namespace J2.Double
open Residue Polynomial

variable {K : Type*} [Field K] {P Q R : Plane K} {D c B k γ i j N n : ℕ}
  {z J : K} {f : Polynomial K}

namespace Column

theorem starts (h : border P = f^n) (hf : f ≠ 0) (he : f.rootMultiplicity 0 = k) :
    Starts P (n*k) := by
  rw [row_order_zero] at he
  exact ⟨h.symm ▸ pow_ne_zero _ hf,by rw [h,trailing_pow _ hf,he]⟩

variable (h : Column D c B k P Q f J)
include h

theorem chart (hk : D < c*k) : Chart P Q 2 3 D c k :=
  ⟨by decide,by decide,by decide,h.dp,hk,h.bound,starts h.first h.monic.ne_zero h.root,
    starts h.second h.monic.ne_zero h.root,J,h.jn,h.equation⟩

theorem other (hz : f.rootMultiplicity z = j) (hj : D < c*j) :
    Chart (center z P) (center z Q) 2 3 D c j := by
  have hn := mt (comp_X_add_C_eq_zero_iff (t := z)).mp h.monic.ne_zero
  have he : (f.comp (X+C z)).rootMultiplicity 0 = j := by
    rw [rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X,← rootMultiplicity_eq_natTrailingDegree,hz]
  refine ⟨by decide,by decide,by decide,h.dp,hj,h.bound,starts ?_ hn he,
    starts ?_ hn he,J,h.jn,?_⟩
  · rw [border_center,h.first,pow_comp]
  · rw [border_center,h.second,pow_comp]
  · rw [center,localJac_subst_y,h.equation]
    simp [y]

variable [CharZero K] [IsAlgClosed K]

theorem focus {G : Plane K} (hw : Piece P Q G R (2*B) N) (hG : border G = border P)
    (hc : c ≤ D) (hk : 0 < k) (hb : k < B) (hi : i < 2*D)
    (hN : i+2*(2*D) < N) (hr : entry R i (2*B-1) = 0)
    (hs : ∀ j < B-k, 1 < j → D < c*j ∧ Sieve.gridTree 2 3 j D c 0 1 j = false) :
    ∃ U V, Piece P Q U V (2*k) N ∧ border U = X^(2*k) ∧ entry V i (2*k-1) = 0 := by
  obtain ⟨g,hg,hgn⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hg
  have gm := h.monic
  rw [hg] at gm
  have hg' := (monic_X_pow k).of_mul_monic_left gm
  have hd := h.deg
  rw [hg,natDegree_mul (pow_ne_zero _ X_ne_zero) hg'.ne_zero,natDegree_X_pow] at hd
  have hh : 2*B = 2*k+2*g.natDegree := by omega
  have he : border P = X^(2*k)*g^2 := by rw [h.first,hg,mul_pow,← pow_mul,mul_comm k]
  have hcop : IsCoprime (X^(2*k)) (g^2) := by
    have ht := coprime_linear hgn
    rw [map_zero,sub_zero] at ht
    exact ht.pow_left.pow_right
  rw [hh] at hw
  obtain ⟨B₁,B₂,R₁,R₂,h₁,h₂,e₁,e₂,hR⟩ := hw.split (by omega) (by omega)
    (monic_X_pow _) (natDegree_X_pow _) (hg'.pow 2) (natDegree_pow _ _) (hG.trans he) hcop (by omega : i < N)
  refine ⟨B₁,R₁,h₁,e₁,?_⟩
  rw [← hh,hr] at hR
  suffices entry R₂ i (2*g.natDegree-1) = 0 by rw [this,add_zero] at hR; exact hR.symm
  by_contra hn
  obtain ⟨z,l,U,V,hl,_,hz',hz,hV,hU,hv⟩ := h₂.local_pole (by omega) (by omega : i < N) hn
  rw [e₂,order_pow hg'.ne_zero] at hz'
  rw [h.first,order_pow h.monic.ne_zero] at hz
  by_cases he' : l = 2
  · cases he'
    have ht := hV.weight hl hU hN hv (h.source.centered z) (by omega)
    omega
  obtain ⟨a,ha,hm⟩ := h.simple
  rw [hg,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hg'.ne_zero),
    rootMultiplicity_eq_zero (by simp [IsRoot,ha]),zero_add] at hm
  have hle := order_le_degree g z
  have hlt := not_full_of_order hg'.ne_zero (show 0 < g.rootMultiplicity a by omega) (by omega) z
  obtain ⟨hp,ht⟩ := hs (f.rootMultiplicity z) (by omega) (by omega)
  have h₀ := (h.other (z := z) rfl hp).gridTree (grid_one _) (grid_one _) le_rfl
  rw [ht] at h₀
  contradiction

end Column

namespace Strip
variable [CharZero K] [IsAlgClosed K]
variable (h : Strip D c B k γ P Q R f J)
include h

theorem focus (hc : c ≤ D) (hk : 0 < k) (hb : k < B) (hi : i < 2*D)
    (hN : i+2*(2*D) < N) (hr : entry R i (2*B-1) = 0)
    (hs : ∀ j < B-k, 1 < j → D < c*j ∧ Sieve.gridTree 2 3 j D c 0 1 j = false) :
    ∃ U V, Piece P Q U V (2*k) N ∧ border U = X^(2*k) ∧ entry V i (2*k-1) = 0 :=
  h.toColumn.focus (h.table.forward N) rfl hc hk hb hi hN hr hs

theorem vanish {E F u : ℕ} (hm : 0 < 2*B)
    (he : 2*D+E = 2*B*γ) (hf : 3*D+F = 3*B*γ)
    (hc : ((γ:ℤ)-c)*(2*B:ℕ) ≤ E) (hu : i+u+(2*B-1)*γ = 3*B*γ)
    (ht : ((E:ℤ)+u-F)*(2*B:ℕ) < E) : entry R i (2*B-1) = 0 := by
  by_contra hr
  have hs := h.table.source h.source (by have := h.bound; omega) he hf
  have h' := h.table.reverse_entry hu
  exact not_le_of_gt ht ((h.table.reverse (u+2*E+1)).global_weight hm (by omega : u+2*E < u+2*E+1)
    (h'.symm ▸ hr) hs hc)

end Strip
end J2.Double
