module

public import J2.ThreeNinetyFive.SevenSource
public import J2.Poles.Direct
public import J2.GD.Terminal
import J2.GD.Swapped
import J2.GD.Jet.Quadratic
import J2.GD.TerminalValue

/-! # Specializing two triple-root contributions at a common place over 47 -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyFive.Seventh
open Polynomial Good IsLocalRing Poles

variable {K : Type*} [Field K]
    {f g A B R S F G : K[X]} {a b c d u v J x y z t : K} {n : ℕ}

variable (O : ValuationSubring K) [CharP (ResidueField O) 47]

def Fixed (a : K) : Prop :=
  ∃ t : ResidueField O, Red O a t ∧ t ≠ 0 ∧ φ (ResidueField O) t = t

theorem conflict (ha : Fixed O a) (hb : Fixed O b)
    (he : a = -b*x^4) (hq : 5*x^4-22*x^3+44*x^2-22*x+5 = 0) : False := by
  obtain ⟨u,hr,_,hu⟩ := ha
  obtain ⟨v,hs,hv,hb⟩ := hb
  have hh := hr.neg.mul (hs.inv hv)
  rw [show -a*b⁻¹ = x^4 by rw [he]; have hn := hs.ne hv; field_simp] at hh
  obtain ⟨r,hr',hr''⟩ := hh.root (by decide)
  have hq' := ((((((Red.ofNat O 5).mul (hr'.pow 4)).sub
    ((Red.ofNat O 22).mul (hr'.pow 3))).add
    ((Red.ofNat O 44).mul (hr'.pow 2))).sub
    ((Red.ofNat O 22).mul hr')).add (Red.ofNat O 5)).of_eq_zero hq
  apply separate hq'
  rw [hr'',map_mul,map_neg,map_inv₀,hu,hb]

variable [CharZero K] [IsAlgClosed K]

theorem reduce (h : GD.Terminal 7 8 3 4 11 A B f g u (4*J)) :
    f.coeff 1 ≠ 0 ∧ Fixed O (src f g * (f.coeff 1)⁻¹^11) := by
  let := Good.closed_residue O
  obtain ⟨c,hc,he⟩ := h.bracket
  have hp := GD.theta_le 8 7 f g
  rw [he,natDegree_C_mul hc,natDegree_X_pow] at hp
  have ds := h.small.low
  have dl := h.large.low
  have df : f.natDegree = 5 := by omega
  have dg : g.natDegree = 6 := by omega
  obtain ⟨d,F,G,_,hd,hf,hg,_,dF,dG,_,h₁,_⟩ :=
    Good.specialize (p:=47) (residue O) (by decide) h.rp h.small.base h.large.base hc he
      (by omega) (by decide) (by omega) h.jet (by omega) (by decide) (by decide)
  obtain ⟨hn,hs,hφ⟩ := source h₁ (dF.trans df) (dG.trans dg)
  have hf' : RedPoly O (Good.dilate d f) (F.map (residue O)) := ⟨F,hf,rfl⟩
  have hg' : RedPoly O (Good.dilate d g) (G.map (residue O)) := ⟨G,hg,rfl⟩
  have ha := hf'.coeff 1
  rw [coeff_dilate,pow_one] at ha
  have hn₁ := left_ne_zero_of_mul (ha.ne hn)
  have hr := (((Red.ofNat O 2).neg.mul (hf'.coeff 5)).mul (hg'.coeff 6)).mul
    ((ha.inv hn).pow 11)
  refine ⟨hn₁,_,?_,mul_ne_zero hs (pow_ne_zero _ (inv_ne_zero hn)),hφ⟩
  rw [coeff_dilate,coeff_dilate] at hr
  convert hr using 1 <;> try rfl
  unfold src
  field_simp

theorem point (h : Direct.Point 7 8 3 4 1 1 1 u J v) (hj : J ≠ 0) :
    v ≠ 0 ∧ u ≠ 0 ∧ Fixed O (J/(u^4*(7*v)^11)) := by
  obtain ⟨A,B,R,he,hd,hr,hdiv⟩ := h
  norm_num only [Nat.cast_ofNat,Nat.cast_one,div_one,pow_one] at he hr hdiv
  obtain ⟨f,g,ht⟩ := he.compress (q:=11) (by simp [hj]) (by decide) (by decide)
    (by decide) rfl
  obtain ⟨hn,hw⟩ := reduce O ht
  have hu := ht.unit
  obtain ⟨l,hl⟩ := GD.jet_exists 1 2 (by decide : 0 < 7) ht.jet.base
  have hv := ht.coefficient (p:=1) (j:=1) (e:=1) (w:=0) (d:=1)
    (by decide) (by decide) (by decide) rfl rfl hd (by rwa [pow_one]) (by simpa) hl
  have hh := hl.first_coeff (by decide)
  norm_num at hh hv
  have h₁ : 7*v = u*f.coeff 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 7 hu)
    linear_combination -7*hv+u^8*hh
  have hf := ht.high (i:=5) (t:=6) (by have := ht.small.low; omega)
    (by have := ht.large.low; omega) rfl rfl
  norm_num at hf
  refine ⟨right_ne_zero_of_mul (h₁.trans_ne (mul_ne_zero hu hn)),hu,?_⟩
  rw [h₁]
  convert hw using 1
  unfold src
  field_simp at hf ⊢
  linear_combination -hf

end J2.ThreeNinetyFive.Seventh
