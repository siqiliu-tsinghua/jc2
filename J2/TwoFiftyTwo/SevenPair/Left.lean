module

public import J2.OneNinetySix.Double
public import J2.Twin.Delay
public import J2.Poles.Face
public import J2.Residue.Two

/-! # The two double roots below the side of slope seven -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyTwo.SevenPair
open Polynomial Poles Residue

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H G : Plane K} {f : K[X]} {w z J v : K} {g : ℕ}

theorem double_law (h : Face 2 3 7 5 7 P Q f J) (hz : f.rootMultiplicity z = 2)
    (hg : (border G).eval z = 1)
    (hv : Value (center z P) (center z (G*Q)) 4 128 10 v) :
    9*v^3*amplitude f 2 z^2 = -(3*J) := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced (by decide +kernel)
    (by decide : Nat.Coprime 10 3) rfl
  obtain ⟨α,T,ht⟩ := path.carry
  obtain ⟨F,he,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at he
  have hf := t.endForm h' path h.first h.second (h.centered z) he (d := 1) rfl (by decide) rfl
  obtain ⟨R,hd,hr,hh⟩ := ht.leading hv (by decide) t.ap t.bp t.first t.second
    (d := 0) (n := 6) (by rw [pow_zero,one_mul]) (by decide) (by decide) hf.da
  rw [Twin.border_test t.ap t.bp,hg,map_one,one_mul] at hh
  rw [amplitude_factor he]
  simpa using hf.double hn hd hr hh

/-- The two double roots have opposite locations but equal squared amplitudes.
A polynomial weight equal to one on this column preserves the obstruction. -/
theorem left (b : Branch P Q H z g 2 3 21 7 7 2 7 5 2)
    {U V : Plane K} (h : Face 2 3 7 5 7 U V (GD.unitLeading (col H)) J)
    (hg : border G = 1) (hv : AtIndex U (G*V) 14 128 10 0) : False := by
  obtain ⟨L,_,ho,_⟩ := b.positions
  obtain ⟨t,ht,ht',hm⟩ := Cover.orbit b
  obtain ⟨h₀,h₀'⟩ := Cover.positive_zero b
  have hn : t ≠ -t := fun he => ht (by linear_combination he/2)
  have hx (w : K) (hw : w ∈ [t,-t]) : (GD.unitLeading (col H)).rootMultiplicity w = 2 := by
    rcases List.mem_cons.mp hw with rfl|hw
    · exact ht' _ rfl
    rw [List.mem_singleton.mp hw]
    exact ht' _ (neg_sq _)
  have hs (w : K) (hw : w ∉ [t,-t]) : (GD.unitLeading (col H)).rootMultiplicity w ≤ 1 := by
    by_cases he : w = 0
    · subst w; omega
    have hc : w^2 ≠ t^2 := fun e => hw (by simpa using sq_eq_sq_iff_eq_or_eq_neg.mp e)
    have := hm w he hc
    omega
  obtain ⟨B,R,hR,hr⟩ := hv
  have hb : border B = (GD.unitLeading (col H))^2 :=
    hR.border_of_degree (by decide) (h.monic.pow 2) (by rw [natDegree_pow,h.degree])
      one_ne_zero (by rw [map_one,one_mul,h.first])
  obtain ⟨p,he,hp⟩ := hR.gather hb h.monic h.degree ((rootMultiplicity_pos h.monic.ne_zero).mp h₀)
    (by decide) (by decide : 10 < 128) (xs := [t,-t]) (by simp [ht,ht.symm,hn])
    (by intro w hw; rw [hx w hw]; decide) (by
      intro w hw hw'
      have := hs w hw'
      rw [show (GD.unitLeading (col H)).rootMultiplicity w = 1 by omega]
      rintro a ⟨D,T,hT,hd,rfl⟩
      by_contra hn'
      have hh := hT.power_weight (by decide) hd (by decide : 10+2*14 < 128) hn'
        ((h.source.multiple G).centered w) (by decide)
      norm_num at hh)
  apply Cancel.double_cover (t := t) _ (b.column_positions ho)
  refine ⟨-J/3,p,div_ne_zero (neg_ne_zero.mpr h.jn) (by norm_num),he.trans hr,?_⟩
  intro w hw
  have hv' := hp w hw
  rw [hx w hw] at hv'
  linear_combination 1/9*double_law h (hx w hw) (by rw [hg,eval_one]) hv'

end J2.TwoFiftyTwo.SevenPair
