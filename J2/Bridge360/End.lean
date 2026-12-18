module

public import J2.Bridge360.Outer
public import J2.Bridge360.Ninth
public import J2.Path.SideOrbits
public import J2.Cluster.Parent

/-! # Excluding a single mass six alongside the seventeenfold crossing -/

@[expose] public section
noncomputable section
namespace J2.Bridge360
open Polynomial Residue Poles
open scoped Classical

open SeventeenLink
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V B R W H T G : Plane K} {z b v J : K} {f F : K[X]} {i j m k : ℕ} {M : ℕ → ℕ → K}

theorem conflict (h : Gap 30 1 24 30 3 U V P Q) (t : Seventeen.Marked 24 P Q f J)
    (hb : b ≠ 0) (hw : (border U).rootMultiplicity b = 12) : False := by
  obtain ⟨M,m⟩ := samples t
  obtain ⟨a,ha,e⟩ := pair h hb hw
  obtain ⟨B,A,he,p⟩ := outer h ha hb e
  obtain ⟨D,hd⟩ := remove_factor h.source p
  have hc : Match D M := by
    intro i l n hil hi hu hn
    have ht := conserve h t m ha hb e he p hi hu (by omega : l+n ≤ 12)
    rw [hd,show 25+i+(l+n) = n+35 by omega,coeff_X_pow_mul] at ht
    exact eq_neg_of_add_eq_zero_right ht
  have hq : M 7 2 = 0 := by
    have ht := conserve h t m ha hb e he p (i := 7) le_rfl (by decide) (by decide : 2 ≤ 12)
    rw [hd,coeff_X_pow_mul',ite_eq_right (by decide),add_zero] at ht
    exact ht
  obtain ⟨_,_,_,s⟩ := t.site
  have hu : (D 3).coeff 0 ≠ 0 := by
    rw [hc 7 3 0 rfl le_rfl (by decide) (by decide)]
    exact neg_ne_zero.mpr (m.values.nonzero s).2
  obtain ⟨g,hg⟩ := ratio hu (fun _ hj => pair_order h.source p hd hj)
  exact m.impossible t (ninth m t hc hq hg)

theorem exclude (g : Routed P Q H z 2 3 90 30 66 24 3 1 6 2 17 ⟨90,30,[(⟨90,30,4,1,30⟩,[6])]⟩) : False := by
  obtain ⟨_,_,hs⟩ := g.legs
  obtain ⟨L,l,F,s,ho,hl⟩ := hs.head.orbits
  have hh : 30 = 24+1*l := s.rise
  obtain rfl : l = 6 := by omega
  change PositiveSide P Q L 2 3 120 90 30 66 24 4 1 6 30 3 at s
  obtain ⟨U,V,P',Q',f,J,h,t,_,hu⟩ := connect (d := 1) g.toBranch s g.centered rfl
    (by decide) (by decide) (by unfold TwoFiftyTwo.seventeenCorners; decide +kernel)
    (by decide) rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b,hb,hw⟩ := Cluster.realize s.col_ne ho
    (show 6 ∈ Opposite.masses F by simp [hl])
  exact conflict h t hb (by rw [hu,hw])

end J2.Bridge360
