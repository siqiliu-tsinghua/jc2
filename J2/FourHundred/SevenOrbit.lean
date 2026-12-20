module

public import J2.Path.Covered
public import J2.Cover.Recover
public import J2.Residue.SwitchedDelay
public import J2.Residue.UnitLeading
import J2.Poles.Five
import J2.FourHundred.SevenSwitch

/-! # The first switched moment of a pair of sevenfold points -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.SevenPair
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ}

variable {n : ℕ}

theorem at_seven (h : Face 3 4 5 3 n P Q f J) (hz : z ≠ 0) (ho : f.rootMultiplicity z = 7)
    (hv : Vanishes (center z Q) (center z (y K^1*P^2)) 28 128 10) : False := by
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [ho] at hF
  have g := h.chart ho (by decide)
  obtain ⟨_,_,path,_,t⟩ := g.forced (a := 2) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial g (by decide)
  have ht := t.endForm g Shifts.refl h.first h.second (h.centered z) hF (d := 1) rfl (by decide) rfl
  obtain ⟨T,hT,hr,hdiv⟩ := hv.unit_leading (by simpa using hz) (by decide) t.ap t.bp
    t.second t.first rfl (by decide) ht.db
  obtain ⟨_,_,hh⟩ := ht.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide)
    (q := 16) rfl
  exact hh.swapped_nonzero (j := 1) (i := 2) SevenSwitch.test
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl hT (by simpa using hdiv) hr

theorem light (h : Face 3 4 5 3 n P Q f J) (hz : f.rootMultiplicity z = 1)
    (hi : i ≤ 10) (hv : Value (center z Q) (center z (G*P^2)) (4*f.rootMultiplicity z) 128 i v) :
    v = 0 := by
  have hs : PowerSource Q (G*P^2) 20 30 3 :=
    ⟨P,15,2,dvd_mul_left _ _,rfl,h.source.swap⟩
  rw [hz] at hv
  obtain ⟨B,R,ht,hb,rfl⟩ := hv
  by_contra he
  have hl := ht.power_weight (by decide) hb (by omega) he (hs.centered z) (by decide)
  omega

open scoped Classical in
theorem early (h : Face 3 4 5 3 n P Q f J) (hn : 0 < n)
    (ho : ∀ z, 0 < f.rootMultiplicity z → f.rootMultiplicity z = 1 ∨ f.rootMultiplicity z = 7)
    (hi : i < 10) (hv : AtIndex Q (G*P^2) (4*n) 128 i v) : v = 0 := by
  obtain ⟨w,hw,ht⟩ := hv.root_sum (c := 1) (by simpa using h.second) one_ne_zero
    h.monic h.degree (by decide) hn (by omega)
  rw [← hw]
  apply Finset.sum_eq_zero
  intro z hz
  have hm := (GD.root_mem h.monic.ne_zero).mp hz
  have hw' := ht z ((rootMultiplicity_pos h.monic.ne_zero).mp hm)
  rcases ho z hm with he|he
  · exact light h he hi.le hw'
  rw [he,map_mul,map_pow] at hw'
  exact (h.chart he (by decide)).switched_early (by decide +kernel)
    (by decide : Nat.Coprime 2 3) rfl hw' (by omega) (by decide)

theorem exclude (h : Face 3 4 5 3 n P Q f J) (hn : 0 < n)
    (hp : Cover.Character 5 2 (3*5) P) (hq : Cover.Character 5 2 (4*5) Q)
    (hz : z ≠ 0) (ho : ∀ t, t^2 = z^2 → f.rootMultiplicity t = 7)
    (hl : ∀ t, t^2 ≠ z^2 → f.rootMultiplicity t ≤ 1)
    (hv : AtIndex Q (y K^1*P^2) (4*n) 128 10 0) : False := by
  apply at_seven h hz (ho z rfl)
  exact hv.recover h.second h.monic h.degree (by decide) hn (by decide)
    hq ((hp.pow 2).weight (by decide) 1) (by decide) (by decide : 1*5 ≡ 1 [MOD 2])
    (by decide) hz (ho z rfl) (by decide) ho (by
      intro t ht he w hw
      have := hl t he
      exact light h (by omega : f.rootMultiplicity t = 1) (by decide) hw)

end J2.FourHundred.SevenPair
