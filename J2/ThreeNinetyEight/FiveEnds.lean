module

public import J2.ThreeNinetyEight.FiveQuiet
import J2.ThreeNinetyEight.TripleJet
import J2.ThreeNinetyOne.Seventh
import J2.Poles.WeightValue
import J2.PowerTrace.Budget

/-! # The double and triple terminal orbits of a five-to-six face -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyEight.Fives
open Polynomial Residue Poles MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f L A B : K[X]} {i j k m n l : ℕ}

variable (h : IntegralAxis.UnitFace 5 6 11 9 2 P Q f J) (s : Sizes f)
include h s

theorem local_value (hz : f.rootMultiplicity z = k) (hk : 0 < k)
    (path : Shifts 5 6 9 k (center z P) (center z Q) U V)
    (hi : i ≤ 21) (j : ℕ) : Value U (y K^j*V) (5*k) 512 i 0 :=
  move h hz hk (fun _ hl => quiet h s (hl.le.trans hi)) path
    ((quiet h s hi).at_order (principal h).1 (order h hz) (Nat.mul_pos (by decide) hk) j)

theorem double (hz : f.rootMultiplicity z = 2) : False := by
  obtain ⟨U,V,path,hc,t⟩ := (h.chart hz (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 16 3) rfl
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have he := t.endForm hc path h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  have hv := local_value h s hz (by decide) path (i := 16) (by decide) 0
  rw [pow_zero,one_mul] at hv
  obtain ⟨T,hT,ht,hdiv⟩ := hv.leading (by decide) t.ap t.bp t.first t.second rfl (by decide) he.da
  have ha := Amplitude.of_lead he.da (by decide) hT ht hdiv
  norm_num at he
  exact (ThreeNinetyOne.Seventh.double he h.jn ha).1 rfl

theorem triple (hz : f.rootMultiplicity z = 3) : False := by
  obtain ⟨U,V,path,hc,t⟩ := (h.chart hz (by decide)).forced
    (by decide +kernel) (by decide : Nat.Coprime 7 2) rfl
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have he := t.endForm hc path h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  obtain ⟨A,B,r⟩ := he.compress (by norm_num [h.jn]) (by decide) (by decide)
    (by decide) (q := 16) rfl
  obtain ⟨g,hg,hd⟩ := GD.jet_truncate 1 r.rp (by decide : 0 < 4) r.jet.base
  have read (i d w : ℕ) (hi : i ≤ 21) (hp : 0 < d) (hl : d ≤ 3)
      (he' : 2*i+7*(1*(5*3)-1) = 7*(w+6*3)) (hw : 1*(5*3)+2*d = w+1*(6*3)+1) :
      g.coeff d = 0 := by
    have hv := local_value h s hz (by decide) path hi w
    rw [← pow_one U] at hv
    obtain ⟨R,hR,hr,hdiv⟩ := hv.weighted_power_leading (p := 1) (m := 5*3)
      (by decide) t.ap t.bp t.first t.second (y_lead K _ _ _) he' (by omega) r.da
    have hy := r.coefficient (j := 1) (p := 1) (v := 0) (by decide) hp (by omega)
      rfl hw hR hr (by simpa only [pow_one] using hdiv) (hg.lower (by omega))
    rw [zero_mul] at hy
    exact (mul_eq_zero.mp hy).resolve_left (pow_ne_zero _ (pow_ne_zero _ r.unit))
  apply r.jet_some (m := 7) (n := 9) (d := 3) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide : Nat.Prime 47) (by decide) (by decide)
    (by decide) hg hd TripleJet.test
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro i (rfl|rfl)
  · exact read 14 2 0 (by decide) (by decide) (by decide) rfl rfl
  exact read 21 3 2 (by decide) (by decide) (by decide) rfl rfl

end J2.ThreeNinetyEight.Fives
