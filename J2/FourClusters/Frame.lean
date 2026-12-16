module

public import J2.FourClusters.Rim

/-! # Reduction of the four-centre configuration to three polynomials of degrees four, three and three -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}

variable {d e r s t : K}


open GD (Agree)
open MvPolynomial (pderiv)

variable {ζ μ η : Fin 4 → K[X]} {ξ : Fin 4 → K}

structure Frame (U V W : Plane K) (f : K[X]) (l J : K) : Prop where
  first : Band U 4
  second : Band V 3
  third : Band W 3
  flat : entry U 1 0 = 0
  rim : border U = X^4+C l*X
  axis : f.eval 0^3 = -l
  root : X^7 ∣ atCurve f U
  source : Identity (phys 4 U) (phys 3 V) (phys 3 W) J
  pair : Pair J l ((border W).eval 0) ((border W).eval (f.eval 0))
    ((border V).eval 0) ((border V).eval (f.eval 0))
  parallel : Agree 3 (C ((border W).eval (f.eval 0))*atCurve f V)
    (C ((border V).eval (f.eval 0))*atCurve f W)

theorem Data.frame [CharZero K] [IsAlgClosed K] (h : Data P Q f J) :
    ∃ U V W g l, Frame U V W g l (J/3) := by
  obtain ⟨ξ,ζ,μ,fam⟩ := h.family
  obtain ⟨U,q⟩ := fam.quartic
  obtain ⟨η,l⟩ := q.lift fam.mass_ne
  obtain ⟨H,c,hp,hh⟩ := l.first q fam h.firstBand
  obtain ⟨T,V,he,ht,hv⟩ := l.cubic q fam hh (l.h41 q fam hp) (by decide)
  obtain ⟨R,W,hq,hr,hw⟩ := l.cubic q fam h.secondBand (l.q61 fam) (by decide)
  have h₀ := l.contact q fam hp he hq 0
  have h₁ := l.contact q fam hp he hq 1
  have hpair := q.pair fam (div_ne_zero h.jn (by norm_num)) h₀ h₁
  let t := -entry U 1 0/entry U 0 1
  let g := ζ 1-C t*X
  have hg : g.eval 0 = ξ 1 := by simp [g,(fam.points 1).zero]
  refine ⟨FourClusters.shear t U,FourClusters.shear t V,FourClusters.shear t W,g,entry U 0 1,q.band.shear t,
    hv.shear t,hw.shear t,shear_flat hpair.ln,?_,by rw [hg,q.outer fam],?_,?_,?_,?_⟩
  · rw [shear_border,q.rim]
  · rw [show g = _ from rfl,shear_eval]
    exact q.fits 1
  · apply physical (h.shear t).jacobian (q.band.shear t) (hh.shear t)
      (ht.shear t) (hr.shear t) (hv.shear t) (hw.shear t) (c := c)
    · rw [hp,map_add,map_mul,map_mul,map_pow,shear_x,shear_C]
    · rw [he,map_add,map_mul,map_mul,map_pow,shear_x]
    rw [hq,map_add,map_mul,map_mul,map_pow,shear_x]
  · rwa [shear_border,shear_border,hg]
  rw [shear_border,shear_border,hg,show g = _ from rfl,shear_eval,shear_eval]
  have hc := h₁.parallel
  rwa [atCurve_border,atCurve_border,(fam.points 1).zero] at hc

end J2.FourClusters
