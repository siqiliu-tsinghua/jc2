module

public import J2.FourLights.Opening
public import J2.Octuple.Rows
public import J2.Residue.WeightedChild

/-! # The ordinary residue at the terminal octuple angle -/

@[expose] public section
noncomputable section
namespace J2.FourLights
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p z a b l : K}
    {f g L : K[X]} {D c m n i j q k N : ℕ}

open Eightfold Eightfold.Angle

theorem Site.tie (h : Site P Q f J) : Tie P Q 2 3 8 2 3 := by
  obtain ⟨U,V,path,_,t⟩ := (h.at_zero h.root (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 2 3) rfl
  obtain ⟨hu,hv⟩ := Sixfold.same path t (by decide)
  rwa [hu,hv] at t

theorem Site.angle (h : Site P Q f J) :
    ∃ u L : K, u ≠ 0 ∧ L ≠ 0 ∧ EndForm 2 3 8 3 (initialCol P 2 3 16)
      (initialCol Q 2 3 24) u L := by
  obtain ⟨F,hF,hn⟩ := order_factor h.monic.ne_zero 0
  rw [h.root] at hF
  have hc := h.chart h.root (by decide)
  have ht : Tie (center 0 P) (center 0 Q) 2 3 8 2 3 := by simpa [center] using h.tie
  have he := ht.endForm hc .refl h.first h.second (h.centered 0) hF
    (d := 2) (by decide) (by decide) (by decide)
  exact ⟨_,(↑(3:ℕ):K)*J/↑(2:ℕ),hn,div_ne_zero (mul_ne_zero (by norm_num) h.jn) (by norm_num),
    by simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using he⟩

theorem Site.select (h : Site P Q f J) (hi : i ≤ 8)
    (hv : AtIndex P (y K^q*Q) 24 128 i v) : Value P (y K^q*Q) 16 128 i v := by
  obtain ⟨B,R,hr,rfl⟩ := hv
  have hb := hr.border_of_degree (by decide) (h.monic.pow 2)
    (by rw [natDegree_pow,h.degree]) one_ne_zero (by rw [map_one,one_mul,h.first])
  have hs := hr.select_power (show (border B).rootMultiplicity 0 = 16 by
    rw [hb,order_pow h.monic.ne_zero,h.root]) (by decide) (by decide)
    (i := i) (by omega) (h.source.multiple _) (by
      intro z hz _
      have := h.lights z hz
      rw [hb,order_pow h.monic.ne_zero]
      constructor
      · omega
      have he : (12:ℤ)+i-18 ≤ 2 := by omega
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (by positivity)) (by omega))
  simpa [center] using hs

/-- A nonzero ordinary residue lets us lower the exterior table. -/
theorem Site.signal (h : Site P Q f J) (hv : AtIndex P Q 24 128 6 0) : False := by
  have hh := h.select (q := 0) (i := 6) (v := 0) (by decide) (by simpa using hv)
  rw [pow_zero,one_mul] at hh
  obtain ⟨u,L,hu,hn,e⟩ := h.angle
  obtain ⟨a,b,t,d,z,ha⟩ := representation e hu
  obtain ⟨g,s⟩ := Octuple.rows e hu ha
  have ht := hh.leading (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second
    rfl (by decide) e.da
  have he := Octuple.trace0 e hu ha g (c := 1) (v := 0) (by
    simpa [Octuple.Trace] using ht)
  exact mul_ne_zero (mul_ne_zero one_ne_zero hu) (s.nonzero hn).1 he.symm

end J2.FourLights
