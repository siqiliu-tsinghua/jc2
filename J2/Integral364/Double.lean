module

public import J2.Integral364.Simple

/-! # Rescaling a double cluster in the original characteristic -/

@[expose] public section
noncomputable section
namespace J2.Integral364
open Polynomial
open scoped Classical

open Good IsLocalRing
variable {K : Type*} [Field K] {R : ValuationSubring K} {A B E T W : K[X]}
    {a b c d z u v w J : K} {i j n m : ℕ}
    {F G H U V M : (ResidueField R)[X]} {r s t : ResidueField R}
open GD

theorem two [IsAlgClosed K] [CharP (ResidueField R) 19]
    (h : Primitive A B E) (hw : 3*A*derivative B-4*derivative A*B = C J)
    (hj : J ≠ 0) (ha : RedPoly R A F) (hb : RedPoly R B G) (he : RedPoly R E H)
    (hf : F ≠ 0) (hg : G ≠ 0) (ho : F.rootMultiplicity r = 6)
    (hp : G.rootMultiplicity r = 8) : 11 ≤ H.rootMultiplicity r := by
  by_contra! hi
  have hh := (h.reduced ha hb he).nonzero hg
  obtain ⟨z,hz,hz'⟩ := lift (r := r) ha hf ((rootMultiplicity_pos hf).mp (by omega))
  have hx : 3*taylor z A*derivative (taylor z B)-4*derivative (taylor z A)*taylor z B = C J := by
    have ht (f : K[X]) : taylorAlgHom z (derivative f) = derivative (taylorAlgHom z f) := by
      change taylor z (derivative f) = derivative (taylor z f)
      simp [taylor_apply,derivative_comp]
    change 3*taylorAlgHom z A*derivative (taylorAlgHom z B)-
      4*derivative (taylorAlgHom z A)*taylorAlgHom z B = C J
    have hc : taylorAlgHom z (C J) = C J := by change taylor z (C J) = C J; simp
    simpa only [map_mul,map_sub,map_ofNat,ht,hc] using congrArg (taylorAlgHom z) hw
  have ht {D : K[X]} {N : (ResidueField R)[X]} (hd : RedPoly R D N) :
      RedPoly R (taylor z D) (taylor r N) := by
    rw [taylor_apply,taylor_apply]
    exact hd.comp ((RedPoly.var _).add hz.const)
  obtain ⟨d,hd⟩ := wide R (source_wide hx hj (by decide : 0 < 6) (by decide : 0 < 8))
  have hs := hd.shrink (ht ha) (ht hb) (at_zero hf ho).2 (at_zero hg hp).2
  obtain ⟨U,hu,du⟩ := around (ht ha) (at_zero hf ho).1 hd.nd hs hd.first
  obtain ⟨V,hv,dv⟩ := around (ht hb) (at_zero hg hp).1 hd.nd hs hd.second
  exact terminal_near (h.translate z) (ht he) hs hd.nd (at_zero hh (z := r) rfl).1
    hi hu du hv dv (by rw [taylor_coeff_zero]; exact hz') (hd.wide hu hv)

end J2.Integral364
