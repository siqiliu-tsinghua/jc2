module

public import J2.ThreeTwentyThree.Third
public import J2.Residue.QuinticPair
public import J2.Residue.RationalWeight
public import J2.Poles.EqualityCap
public import J2.Poles.DataLevel
public import J2.OneFifty.Endgame
public import J2.GD.TerminalValue
public import J2.Path.Covered
public import J2.ThreeTwentyThree.Table

/-! # Separating the second moment of a triple root by a quintic weight -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyThree
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T : Plane K} {f : K[X]} {z w J : K}

namespace Triples

theorem select (h : Data 4 5 8 7 8 1 P Q R f J) (hz : f.rootMultiplicity z = 3)
    (hh : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 3) (a b : K) :
    ∃ w c : K, z ≠ w ∧ ∀ t : K, t ≠ z → 1 < f.rootMultiplicity t →
      Silent P (QuinticPair.weight z w a b c*Q) 4 (f.rootMultiplicity t) 100 15 t := by
  by_cases he : ∃ w, w ≠ z ∧ 1 < f.rootMultiplicity w
  · obtain ⟨w,hw,hw'⟩ := he
    have hm := (hh w).resolve_left (by omega)
    obtain ⟨U,V,path,_,u⟩ := (h.toFace.chart hm (by decide)).forced
      (a := 5) (b := 2) (by decide +kernel) (by decide) rfl
    obtain ⟨c,S,hs⟩ := path.carry
    refine ⟨w,c,hw.symm,?_⟩
    intro t ht ht'
    have ht₀ := (hh t).resolve_left (by omega)
    have htw : t = w := by
      by_contra hn
      have := three_orders h.monic.ne_zero ht hn hw.symm
      rw [h.degree] at this
      omega
    subst t
    rw [hm]
    intro v hv
    exact Carry.early hs hv (by decide) u.ap u.bp u.first u.second
      (QuinticPair.other z w a b c _) (by decide) (by decide)
  exact ⟨z+1,0,by simp,fun t ht ht' => False.elim (he ⟨t,ht,ht'⟩)⟩

theorem isolate (h : Data 4 5 8 7 8 1 P Q R f J)
    (hz : f.rootMultiplicity z = 3) (h₀ : f.rootMultiplicity 0 = 1)
    (G : Plane K) (hb : Bound (dir 1 1) G 5)
    (ho : ∀ t : K, t ≠ z → 1 < f.rootMultiplicity t →
      Silent P (G*Q) 4 (f.rootMultiplicity t) 100 15 t) :
    Value (center z P) (center z (G*Q)) 12 100 15 0 := by
  have hn : z ≠ 0 := by rintro rfl; omega
  obtain ⟨W,hw,he⟩ := Data.diagonal_test h.table.monic (by decide) h.table.first h.table.second hb
    (N := 100) (i := 15) (by decide)
  obtain ⟨v,he',hv⟩ := hw.gather (r := 4) (m := 8) h.first h.monic h.degree
    ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega)) (by decide) (by decide : 15 < 100)
    (xs := [z]) (by simp [hn.symm]) (by intro t ht; rw [List.mem_singleton.mp ht,hz]; decide) (by
      intro t ht hne
      rcases (show 1 ≤ f.rootMultiplicity t from ht).eq_or_lt with h₁|h₁
      · rw [← h₁]
        rintro v ⟨_,_,hR,hB,hv⟩
        by_contra hx
        exact absurd (hR.power_weight (by decide) hB (by decide : 15+2*(4*8) < 100)
          (hv.trans_ne hx) ((h.source.multiple G).centered t) (by decide)) (by decide)
      exact ho t (by simpa using hne) h₁)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,he] at he'
  simpa only [hz,he'] using hv z (by simp)

theorem column (h : Data 4 5 8 7 8 1 P Q R f J)
    (hz : f.rootMultiplicity z = 3) (h₀ : f.rootMultiplicity 0 = 1)
    (hh : ∀ t, f.rootMultiplicity t ≤ 1 ∨ f.rootMultiplicity t = 3) : False := by
  obtain ⟨U,V,path,u,t⟩ := (h.toFace.chart hz (by decide)).forced
    (a := 5) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨a,b,T,ht⟩ := path.carry_denominator
  obtain ⟨w,c,hw,hs⟩ := select h hz hh a b
  have hv := isolate h hz h₀ _ (QuinticPair.bound z w a b c) hs
  obtain ⟨W,hW,hB⟩ := QuinticPair.selected hw a b c T
  have hc : Carry (center z P) (center z Q) U V a (MvPolynomial.C b+x K*T) := by
    intro G m N i v
    simpa only [pow_one] using @ht 1 G m N i v
  obtain ⟨L,hl,hr,hdiv⟩ := Carry.leading hc hv (by decide) t.ap t.bp t.first t.second hW
    rfl (by decide) (u.first.column_degree t.ap t.bp t.first)
  rw [hB] at hdiv
  obtain ⟨F,hF,_⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  have hend := t.endForm u path h.first h.second (h.toFace.centered z) hF (d := 1) rfl (by decide) rfl
  obtain ⟨f',g',ang⟩ := hend.compress (by norm_num [h.jn]) (by decide) (by decide) (by decide)
    (q := 13) rfl
  obtain ⟨l,hj,hj'⟩ := GD.jet_truncate 1 ang.rp (by decide : 0 < 3+1) ang.jet.base
  have hne := ang.jet_nonzero (m := 6) (n := 7) (p := 31) (by decide) (by decide) rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hj hj' Third.test
  have he := ang.coefficient (j := 1) (p := 1) (v := 0) (w := 2)
    (by decide) (by decide) (by decide) rfl rfl hl (by simpa only [pow_one] using hr)
    (by simpa only [pow_one] using hdiv) hj
  rw [zero_mul] at he
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ang.unit)) hne he

end Triples

theorem triples (g : Routed P Q H z 4 5 56 8 56 8 8 1 8 7 3 ⟨56,8,[]⟩) : False := by
  have h := g.toBranch
  obtain ⟨_,_,_,_,t,_,_⟩ := Cover.full h (γ := 9) rfl rfl
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.corners ho hz
  rw [show (Sieve.Edge.mk 56 8 8 1 8 7 3).corners 4 5 =
      [(0,[3,1,1,1,1]),(0,[3,3,1])] by decide +kernel,
    List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at hh
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := by
    rw [(h.column_positions ho).order_zero,← Opposite.masses_total]
    rcases hh with hh|hh <;> rw [hh.2] <;> rfl
  have h₁ : (GD.unitLeading (col H)).rootMultiplicity (z^8) = 3 := by
    rw [(h.column_positions ho).order (pow_ne_zero 8 h.root_ne),pow_one,hz]
  obtain ⟨_,_,_,u⟩ := t.reduce_level (by decide : 0 < 1) (by decide) rfl (by decide)
    (by omega) (by omega) (by intro i hi hi'; omega)
  apply Triples.column u h₁ h₀
  intro v
  by_cases hv : v = 0
  · rw [hv,h₀]; omega
  rw [(h.column_positions ho).order hv,pow_one]
  by_cases ht : 0 < L.rootMultiplicity v
  · have he := (Opposite.masses_mem L).mpr ⟨v,(GD.root_mem ho.orbits.ne).mpr ht,rfl⟩
    rcases hh with hh|hh <;> simp [hh.2] at he <;> omega
  omega

end J2.ThreeTwentyThree
