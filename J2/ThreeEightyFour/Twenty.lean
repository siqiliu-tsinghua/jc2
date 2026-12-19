module

public import J2.ThreeEightyFour.Table
public import J2.TripleTwenty.End
public import J2.ThreeSixty.Control

/-! # A twentyfold root with two light horizontal neighbours -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour
open Polynomial Residue Poles Cluster TripleTwenty MomentOrder

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W : Plane K} {z w a b J : K} {f : K[X]}

open scoped Classical
variable {i d : ℕ} {v l : K} {L S : K[X]}

private theorem before_thirteen (t : Tie P Q 3 4 20 1 2)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Model (MvPolynomial.C a*focus 1 2 60 P)
      (MvPolynomial.C b*focus 1 2 80 Q) L S l)
    (hi : i ≤ 13) (hd : i = 13 → 1 ≤ d)
    (hv : Value P (y K^d*Q) 60 100 i v) : v = 0 := by
  rcases lt_or_ge (2*i+59) (80+d) with hl|hl
  · have hy := (bound_y K (inward 1 2)).pow d
    have hq : Bound (inward 1 2) (y K^d*Q) (-((1:ℤ)*↑(80+d:ℕ))) :=
      (hy.mul t.second).mono (by rw [inward_one]; norm_num)
    exact hv.early (n := 2*i+60) (by decide) t.ap t.bp t.first (hq.mono (by omega))
      (by omega) (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hl
  have hh := TripleTwenty.move hv t (j := j) (by omega) (by omega) ha b
  have he := TripleSixteen.early h.toFace h.small (by decide) (by omega) hh
  exact (mul_eq_zero.mp he).resolve_left (div_ne_zero hb ha)

private theorem twenty (g : Face 3 4 12 2 24 P Q f J) (hz : f.rootMultiplicity z = 20)
    (ht : RatioMoment.Control P Q 72 36 48) : False := by
  obtain ⟨a,b,l,L,S,t,ha,hb,h⟩ := resolve_twenty (g.chart hz (by decide))
  have hc : (group f 20).card ≤ 1 := by
    have hs : group f 20 ⊆ {z} := by
      intro x hx
      by_contra hn
      have hl := Cover.two_orders g.monic.ne_zero (show x ≠ z by simpa using hn)
      rw [hz,g.degree,(mem_group (by decide : 0 < 20)).mp hx] at hl
      omega
    exact (Finset.card_le_card hs).trans (by simp)
  have quiet (i : ℕ) (hi : i ≤ 13) : Quiet P Q 100 i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      let m := if i = 13 then 1 else 0
      apply RatioMoment.separate_group (w := m) (by decide) (by omega)
        g.first g.monic ht.degree hc
      · intro x hx d v hd hv
        by_cases he : x = z
        · subst x
          rw [hz] at hv
          exact before_thirteen t ha hb h hi (fun e => by simpa [m,e] using hd hz) hv
        have hl := Cover.two_orders g.monic.ne_zero he
        rw [hz,g.degree] at hl
        exact light (g.source.centered x).single (by omega) (l := 12) (by decide)
          (by omega) (by omega) (by omega) hv
      intro j hj
      dsimp [m] at hj
      apply ht.vanish (by omega) (fun p hp => ih p hp (by omega))
      split at hj <;> omega
  have ho : (border P).rootMultiplicity z = 60 := by
    rw [g.first,order_pow g.monic.ne_zero,hz]
  have h₀ := TripleTwenty.move ((quiet 13 le_rfl).at_order ht.monic ho (by decide) 0)
    t (j := 5) rfl (by decide) ha b
  obtain ⟨B,U,hu,he⟩ := ht.test (N := 100) (i := 14) (by decide)
    (fun j hj => quiet j (by omega)) (F := TripleTwenty.test z 2) (d := 2)
    (by simp [TripleTwenty.test,natDegree_pow]) (by decide)
  have hw := hu.border_of_degree (by decide) ht.monic ht.degree
    (one_ne_zero (α := K)) (by simp)
  have hx (w : K) : (border B).rootMultiplicity w = 3*f.rootMultiplicity w := by
    rw [hw,g.first,order_pow g.monic.ne_zero]
  have hv : Value (center z P) (y K^2*center z Q) 60 100 14 0 := by
    rw [← TripleTwenty.centered,← he]
    refine hu.select_power (by rw [hx,hz]) (by decide) (by decide) (by decide)
      (g.source.multiple _) ?_
    intro w hw _
    have hl := Cover.two_orders g.monic.ne_zero hw
    rw [hz,g.degree] at hl
    rw [hx]
    norm_num
    omega
  have h₂ := TripleTwenty.move hv t (j := 5) rfl (by decide) ha b
  exact h.impossible (by simpa only [mul_zero,pow_zero,one_mul] using h₀) (by rwa [mul_zero] at h₂)

theorem track15 (g : Routed P Q H z 3 4 72 24 60 24 3 1 12 2 20 ⟨60,6,[]⟩) : False := by
  obtain ⟨U,V,J,h,_,_,ht⟩ := ThreeSixty.controlled g.toBranch g.centered
    (by decide) (by decide) rfl (e := 15) rfl
  obtain ⟨w,_,hw,_⟩ := Cover.orbit g.toBranch
  exact twenty h (hw w rfl) ht

end J2.ThreeEightyFour
