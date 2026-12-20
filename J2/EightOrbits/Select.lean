module

public import J2.EightOrbits.Sheet
import J2.OneFifty.Endgame

/-! # Reading a test at the centre of multiplicity twenty-four -/

@[expose] public section
noncomputable section
namespace J2.EightOrbits
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V H G R S T : Plane K} {f L A B : K[X]} {z w a b c J v : K} {i j k n m l N : ℕ}

omit [CharZero K] [IsAlgClosed K] in
theorem back (hA : A.eval 0 = 0) (hm : 0 < m)
    (h : AtIndex (translateY A P) (translateY A Q) m N i v) :
    AtIndex P Q m N i v := by
  obtain ⟨B,R,hw,hr⟩ := h
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := hw.data
  have h₀ : (-A).eval 0 = 0 := by simp [hA]
  have he (W : Plane K) : translateY (-A) (translateY A W) = W := by
    simp [translateY,subst_subst,subst_along]
  refine ⟨translateY (-A) B,translateY (-A) R,
    ⟨⟨hw.monic.bound.translateY _,(hw.monic.bound.translateY_top _).trans hw.monic.top⟩,
    hw.low.subst (bound_x K _) ((bound_y K _).add ((along_bound (-A)).mono (by decide))),translateY (-A) V,translateY (-A) H,translateY (-A) Z,
    translateY (-A) T,by rwa [translateY_border h₀,translateY_border h₀],?_,?_⟩,?_⟩
  · have ht := congrArg (translateY (-A)) hp
    rwa [he,map_add,map_mul,map_mul,map_pow,show translateY (-A) (x K) = x K from subst_x ..] at ht
  · have ht := congrArg (translateY (-A)) hq
    simpa only [he,map_add,map_mul,map_pow,show translateY (-A) (x K) = x K from subst_x ..] using ht
  have hR : Bound (axis 1) R (↑(m-1:ℕ)) := by rw [Nat.cast_sub hm,Nat.cast_one]; exact hw.low
  rw [← slice_coeff,hR.translateY_top,slice_coeff,hr]

theorem Sheet.select (h : Sheet P Q f J z) (hA : X^2 ∣ A)
    (hp : Level (dir 1 1) (translateY A P) 66) (hq : Level (dir 1 1) (translateY A Q) 99)
    (hj : j ≤ 3) (hg : x K^(38*j) ∣ zoom 38 11 G)
    (hl : Level (dir 1 1) (translateY A G) (4*j)) :
    Value (center z P) (center z (G*Q)) 48 1024 (35+4*j) 0 := by
  have hn : border P ≠ 0 := h.first.symm ▸ pow_ne_zero _ h.monic.ne_zero
  have hd : (border P).natDegree = 66 := by rw [h.first,natDegree_pow,h.degree]
  have h₀ : A.eval 0 = 0 := by obtain ⟨U,rfl⟩ := hA; simp
  have hu : Level (dir 1 1) (translateY A (G*Q)) (4*j+99) := by
    rw [map_mul]
    exact (hl.mul hq).mono (by simp only [Nat.cast_add,add_mul,le_refl])
  obtain ⟨B,R,ht,hr⟩ := back h₀ (by decide : 0 < 66)
    (above_level hp hu (by rwa [translateY_border h₀]) (by rwa [translateY_border h₀])
      (by decide) (by decide) (N := 1024) (i := 35+4*j) (by norm_num; omega))
  have he (t : K) : (border B).rootMultiplicity t = 2*f.rootMultiplicity t := by
    rw [ht.full_order (by decide) hn hd,h.first,order_pow h.monic.ne_zero]
  rw [← hr]
  apply ht.select_custom (by rw [he,h.large]) (by decide) (by decide) (by omega)
  intro t htz ht'
  have hz : t = 0 := by
    by_contra hne
    have hd' := three_orders h.monic.ne_zero htz hne h.nonzero
    rw [h.large,h.small,h.degree] at hd'
    rw [he] at ht'
    omega
  subst t
  rw [he,h.small]
  intro u hu'
  apply silent h.toFace h.small h.support hj hg
  simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hu'

end J2.EightOrbits
