module

public import J2.TwentyFour396.Sites
import J2.Poles.NestedSplit
import J2.FourHundred.SevenSwitch
import J2.Residue.ScaleZero
import J2.Residue.UnitLeading
import J2.Cover.Recover
import J2.Poles.Five

/-! # The coefficient of order eighteen in the switched moment is nonzero -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial Residue Poles Cluster Opposite

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f L : K[X]} {z w J : K}

private theorem at_seven (h : Face 3 4 3 5 24 P Q f J) (ho : f.rootMultiplicity z = 7)
    (hv : Vanishes (center z Q) (center z (P^2)) 28 128 5) : False := by
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [ho] at hF
  have g := h.chart ho (by decide)
  obtain ⟨_,_,path,_,t⟩ := g.forced (a := 1) (b := 3) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial g (by decide)
  have ht := t.endForm g Shifts.refl h.first h.second (h.centered z) hF (d := 2) rfl (by decide) rfl
  have hv' : Vanishes (center z Q) (center z (1*P^2)) 28 128 5 := by rwa [one_mul]
  obtain ⟨T,hT,hr,hdiv⟩ := hv'.unit_leading (by simp) (by decide) t.ap t.bp
    t.second t.first rfl (by decide) ht.db
  obtain ⟨_,_,hh⟩ := ht.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide)
    (q := 16) rfl
  exact hh.swapped_nonzero (j := 1) (i := 2) FourHundred.SevenSwitch.test
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl hT (by simpa using hdiv) hr

open scoped Classical in
private theorem child (g : Face 3 4 3 5 24 P Q f J)
    (o : Orbits f L 3 0) (hl : masses L = [7,1])
    (hp : Cover.Character 2 3 0 P) (hq : Cover.Character 2 3 0 Q)
    (hv : AtIndex Q (P^2) 96 128 5 0) : False := by
  obtain ⟨a,ha,hh⟩ := (masses_mem L).mp (by simp [hl] : 7 ∈ masses L)
  have hn : a ≠ 0 := by
    rintro rfl
    exact o.nz ((mem_roots o.ne).mp (Multiset.mem_toFinset.mp ha))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 3)
  have hz' : z ≠ 0 := by rintro rfl; simp [← hz] at hn
  have ho : f.rootMultiplicity z = 7 := by rw [o.order hz',hz,hh]
  refine at_seven g ho (hv.recover g.second g.monic g.degree (by decide) (by decide) (by decide)
    hq (hp.pow 2) (by decide) (by decide : 2*2 ≡ 1 [MOD 3]) (by decide)
    hz' ho (by decide) ?_ ?_)
  · intro t ht
    have ht' : t ≠ 0 := by rintro rfl; simp [hz,hn.symm] at ht
    rw [o.order ht',ht,hz,hh]
  intro t ht hne v hw
  have hn : t ≠ 0 := by rintro rfl; rw [o.order_zero] at ht; omega
  have hc := other_order o.ne hh (show t^3 ≠ a by rwa [← hz])
  have hd : L.natDegree = 8 := by rw [← masses_total,hl]; rfl
  have ht' : f.rootMultiplicity t = 1 := by rw [o.order hn] at ht ⊢; omega
  rw [ht',map_pow] at hw
  exact (g.chart ht' (by decide)).switched_early (p := 2) (G := 1) (by decide +kernel)
    (by decide : Nat.Coprime 8 3) rfl (by rw [one_mul]; exact hw) (by decide) (by decide)

theorem Stage.forward (h : Stage P Q H f L J z) (hv : AtIndex Q (P^2) 108 1024 18 0) :
    False := by
  have ht := local_value h.toFace h.site (by decide) hv
  have hu := ht.next_power (by decide) h.tie.ap h.tie.bp h.tie.first h.tie.second
    (j := 5) (M := 128) rfl (by decide)
  obtain ⟨α,β,J,hα,hβ,hg⟩ :=
    normalized_child (h.toFace.chart h.site (by decide)) h.tie h.cut h.split
  refine child hg h.orbits h.orders
    ((h.tie.first.focus_character h.tie.bp (by decide) (by decide)).scale α)
    ((h.tie.second.focus_character h.tie.bp (by decide) (by decide)).scale β) ?_
  rw [mul_pow,← map_pow]
  exact hu.scale_zero hβ _

end J2.TwentyFour396
