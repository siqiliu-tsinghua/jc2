module

public import J2.ThreeNinetyOne.Eleven.ShortOuter

/-! # Propagating divisibility through the product of both fourth roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

def divided (b : K) (h : K[X]) := C (7:K)⁻¹*drift b h

theorem drift_bound (hv : Red O v 0) (hn : v ≠ 0) (hw : RedPoly O (Good.dilate v⁻¹ w) W)
    (hu : w.coeff 0 = 1) (hb : Red O β 1) (hp : RedPoly O (C (7:K)⁻¹*derivative N) P)
    (he : Agree 55 ((Good.dilate v⁻¹ w)^4) (L β*N)) :
    CoeffBound O v afterSeven (divided (v*β) w) := by
  have hh (i : ℕ) (hi : i < 49) : v⁻¹*(divided (v*β) w).coeff i ∈ O := by
    cases i with
    | zero =>
      rw [divided,coeff_C_mul,drift,coeff_sub,coeff_ofNat_mul,mul_coeff_zero,radial_coeff,
        coeff_C_mul,mul_coeff_zero,coeff_X_zero]
      simp
    | succ i =>
      have hq := drift_small hw (by simp [coeff_dilate,hu]) hb hp he (by omega : i+1 < 55)
      rw [divided,coeff_C_mul,drift_coeff,Stretch.root hn w (i+1),Stretch.root hn w i]
      convert mul_mem (hv.pow i).mem hq using 1
      rw [pow_succ]
      field_simp
  refine ⟨fun i hi => ?_,fun i hi _ => hh i hi⟩
  simpa only [← mul_assoc,mul_inv_cancel₀ hn,one_mul] using mul_mem hv.mem (hh i hi)

theorem Profile.direction [CharZero K] [CharP (ResidueField O) 7] [IsAlgClosed K]
    (pr : Profile O f g h r t l w v z c e W) :
    ∃ β, Bands O (Good.dilate v⁻¹ w) β ∧ CoeffBound O v afterSeven (divided (v*β) w) := by
  obtain ⟨β,N,hb,he,hN,hd⟩ := pr.factor
  obtain ⟨P,hp⟩ := pr.derivative he hN hd
  have ht := pr.stage.roots
  have hh : Agree 55 ((Good.dilate v⁻¹ w)^4) (L β*N) := by
    simpa only [he,map_pow] using agree_dilate ht.right v⁻¹
  exact ⟨β,Short.bands ht.large (by simp [coeff_dilate,ht.w0]) hb hp hh,
    drift_bound pr.stage.vel pr.nz ht.large ht.w0 hb hp hh⟩

theorem divided_mul (l w : K[X]) (a : K) :
    divided a (l*w) = divided a w*l + C 4*((C (7:K)⁻¹*GD.radial l)*(L a*w)) := by
  simp only [divided,drift,GD.radial,derivative_mul,map_ofNat]
  ring

theorem divided_agree (he : Agree n h f) (a : K) : Agree n (divided a h) (divided a f) :=
  (Agree.refl _).mul (((Agree.refl _).mul ((Agree.refl _).mul he.radial)).sub
    ((Agree.refl _).mul ((Agree.refl _).mul he)))

namespace Fine

theorem sample.divided_root [CharZero K] [CharP (ResidueField O) 7]
    (s : sample O v z h 7⁻¹ x) (pr : Profile O f g h r t l w v z c e W)
    (sol : Solid O r c) (hb : Bands O (Good.dilate v⁻¹ w) β)
    (hw : CoeffBound O v afterSeven (divided (v*β) w)) :
    CoeffBound O v offSeven h ∧ CoeffBound O v afterSeven (divided (v*β) h) := by
  have st := pr.stage
  have hl := CoeffBound.outer pr sol
  have ht := CoeffBound.inner st.vel pr.nz st.roots.large
  have hp := CoeffBound.linear st.vel pr.nz hb.root
  have hr := CoeffBound.radial pr sol (s.outer_linear pr sol hb)
  have he := st.roots.product.lower (by decide : 49 ≤ 55)
  refine ⟨(hl.mul ht).convert_left he,?_⟩
  apply CoeffBound.convert_left _ (divided_agree he _)
  rw [divided_mul]
  exact (hw.carry hl).add ((hr.carry (hp.mul ht)).scale (Red.ofNat O 4).mem)

end Fine

end Short

end J2.ThreeNinetyOne.Eleven
