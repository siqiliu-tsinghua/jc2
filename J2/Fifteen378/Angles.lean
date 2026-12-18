module

public import J2.Fifteen378.Moments
public import J2.Poles.WeightValue
public import J2.Poles.IntegralSimple
public import J2.Poles.Nodes
public import J2.TwoNinetyFour.Fifth
public import J2.Residue.RootSum

/-! # Terminal signals on the integral and cubic splits -/

@[expose] public section
noncomputable section
namespace J2.Fifteen378
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q G : Plane K} {f : K[X]}
    {J z v u : K} {k : ℕ}

variable [CharZero K] [IsAlgClosed K]

theorem five_signal (h : Face 2 3 12 4 15 P Q f J) (hz : f.rootMultiplicity z = 5)
    (hv : Value (center z P) (center z Q) 10 160 14 v)
    (hw : Value (center z P) (center z (y K*Q)) 10 160 14 u) :
    4*v^4*amplitude f 5 z = -(2*J) ∧ u = z*v := by
  have hc := h.chart hz (by decide)
  have hs : Sieve.children 2 3 12 4 5 (Sieve.survives 2 3 5) = false := by decide +kernel
  have hcop : Nat.Coprime 7 3 := by decide
  refine ⟨?_,by simpa using hc.weight_value hs hcop rfl rfl (by decide) hv hw⟩
  obtain ⟨U,V,path,h',t⟩ := hc.forced hs hcop rfl
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  have hf := t.endForm h' path h.first h.second (h.centered z) hg (d := 1) rfl (by decide) rfl
  obtain ⟨R,hR,hr,hd⟩ := (hv.shifts (by decide) path).leading
    (by decide) t.ap t.bp t.first t.second rfl (by decide) hf.da
  refine TwoNinetyFour.amplitude ?_ (by norm_num [h.jn]) hR hr hd
  rw [amplitude_factor hg,show (3:K)*(2*J)/2 = 3*J by ring]
  simpa using hf

theorem simple_signal (h : Face 2 3 6 10 15 P Q f J) (hz : f.rootMultiplicity z = 1)
    (hv : Value (center z P) (center z Q) 2 160 10 v) :
    12*v^2*((derivative f).eval z)^3 = J := by
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 5 1) rfl
  obtain ⟨g,hg,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  have hf := t.endForm h' path h.first h.second (h.centered z) hg (d := 1) rfl (by decide) rfl
  obtain ⟨R,hR,hr,hd⟩ := (hv.shifts (by decide) path).leading
    (by decide) t.ap t.bp t.first t.second rfl (by decide) hf.da
  have he := hf.simple_integral hR hr hd
  rw [hg,pow_one,derivative_mul]
  simpa using he

theorem light (h : Face 2 3 12 4 15 P Q f J) (hk : 0 < k) (hl : k ≤ 2)
    (hv : Value (center z P) (center z (G*Q)) (2*k) 160 14 v) : v = 0 := by
  obtain ⟨B,R,hR,hB,he⟩ := hv
  by_contra hn
  have := hR.power_weight (by omega) hB (by decide) (he.trans_ne hn)
    ((h.source.multiple G).centered z) (by omega)
  omega

end J2.Fifteen378
