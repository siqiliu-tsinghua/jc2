module

public import J2.Six350.Simple
public import J2.Six350.Vanish
public import J2.Six350.Split

/-! # The three paired simple points for the branch of type 3 to 7 -/

@[expose] public section
noncomputable section
namespace J2.Six350
open Polynomial Poles Residue Cluster

open TwoHundred

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f : K[X]} {z J v : K}

theorem simple_value (h : Face 3 7 2 5 6 P Q f J) (hz : f.rootMultiplicity z = 1)
    (hv : Value (center z Q) (center z (P^3)) 7 200 5 v) :
    21*v^3*(eval z (derivative f))^4 = 4*J := by
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  have he : eval z (derivative f) = F.eval z := by
    rw [hz,pow_one] at hF
    rw [hF,derivative_mul,derivative_X_sub_C]
    simp
  rw [hz] at hF
  obtain ⟨U,V,path,g,t⟩ := (h.chart hz (by decide)).forced (a := 5) (b := 3)
    (by decide +kernel) (by decide) rfl
  have ht := t.endForm g path h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  rw [map_pow] at hv
  obtain ⟨T,hT,hr,hdiv⟩ := (hv.power_path (by decide) path).leading
    (by decide) t.ap t.bp t.second (t.first.inward_power 3) rfl (by decide) ht.db
  rw [t.first.initial_power] at hdiv
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one] at ht
  rw [he]
  exact simple37 ht h.jn hT hr hdiv

theorem no_pairs (h : Face 3 7 2 5 6 P Q f J) (hp : Pairs f) (h₁ : mirror P = P)
    (h₂ : mirror Q = Q) (he : AtIndex Q (P^3) 42 200 5 0) : False := by
  obtain ⟨d,hd,hf⟩ := hp.normalized h.monic h.degree h.clock
  let t := 4*J/(21*16*d^10*202309632)
  have ht : t ≠ 0 := by simp [t,hd,h.jn]
  obtain ⟨a,b,c,hab,hac,hbc,hn,ha₁,ha₂,hb₁,hb₂,hc₁,hc₂⟩ := hp.reps
  obtain ⟨v,hs,hv⟩ := he.all_roots (r := 7) (c := 1)
    (by rw [map_one,one_mul,h.second]) one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide) hn
    (by
      intro z hz
      simp at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
    (by simp [ha₁,ha₂,hb₁,hb₂,hc₁,hc₂])
  have pair (z : K) (hz : f.rootMultiplicity z = 1) (hz' : f.rootMultiplicity (-z) = 1)
      (hm : z ∈ [a,-a,b,-b,c,-c]) (hm' : -z ∈ [a,-a,b,-b,c,-c]) :
      Cubic.p (z^2/d) = 0 ∧ v z^3 = t*Cubic.q (z^2/d) ∧ v z = v (-z) := by
    have ha := hv z hm
    have hb := hv (-z) hm'
    rw [hz,mul_one] at ha
    rw [hz',mul_one] at hb
    obtain ⟨hx,hh⟩ := hf.values hd hz
    have hv := simple_value h hz ha
    rw [hh] at hv
    refine ⟨hx,?_,ha.paired hb h₂ (by rw [map_pow,h₁]) (by decide)
      (by decide) (by decide) (by decide)⟩
    unfold t
    rw [div_mul_eq_mul_div,eq_div_iff (by simp [hd])]
    linear_combination Cubic.q (z^2/d)*hv - 21*(v z)^3*16*d^10*Cubic.inverse hx
  obtain ⟨ha,ha',ea⟩ := pair a ha₁ ha₂ (by simp) (by simp)
  obtain ⟨hb,hb',eb⟩ := pair b hb₁ hb₂ (by simp) (by simp)
  obtain ⟨hc,hc',ec⟩ := pair c hc₁ hc₂ (by simp) (by simp)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,← ea,← eb,← ec] at hs
  have inj {x y : K} (h : x ≠ y) : x/d ≠ y/d := mt (div_left_inj' hd).mp h
  exact Cubic.no_sum ha hb hc (inj hab) (inj hac) (inj hbc) ht
    ha' hb' hc' (by linear_combination hs/2)

theorem three (h : Branch P Q H z 50 3 7 40 10 5 1 10 4 6) : False := by
  obtain ⟨P,Q,R,f,J,w,t,h,p⟩ := profile (by decide) h
  have hv := sextuple (i := 22) (j := 104) (by decide) h p
  obtain ⟨U,V,H,path,g,t,u,s,hp⟩ := resolve_six (a := 3) (d := 2) (e := 5) (ms := [1,1,1])
    (by decide) (by decide +kernel) h p
  obtain ⟨P,Q,J,hf,h₁,h₂,he⟩ := mirrored (j := 5) (M := 200) g t u s
    (hv.power_path (by decide) path) (by decide) rfl (by decide)
  exact no_pairs hf hp h₁ h₂ he

end J2.Six350
