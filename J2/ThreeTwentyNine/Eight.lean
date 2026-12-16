module

public import J2.TwoFiftyTwo.Links
public import J2.CommonRow.Compatible

/-! # Four ramified sides above a marked eightfold crossing -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

/-- Intermediate triples at numerators nineteen and sixteen are
too deep to affect the third-order pole on the selected component. -/
theorem late_triple {c : ℕ} (hc : c ≤ 13)
    (hs : (live 2 3 27 c 27 0 1 3).all (fun t => decide (7*t.b < t.a)) = true) :
    SideVanish K 2 3 27 c 3 28 := by
  intro U V k i N w hk hi hn h hv
  have ht := h.heavy
  obtain rfl : k = 3 := by
    have := Nat.mul_le_mul_right k hc
    omega
  obtain ⟨R,S,a,b,d,e,path,g,t,u,hh⟩ := h.resolve
  have hD := u.weight
  have hb := u.bp
  have ha : 7*b < a := by
    rcases hh with he|⟨he,L,hw,hl⟩
    · have he' := u.critical_eq he g.bound (by decide)
      have := Nat.mul_le_mul_left b (show 122 ≤ (2+3)*27-c by omega)
      omega
    obtain ⟨_,_,ht'⟩ := Cluster.split g (show Parent R 2 27 27 from fun _ _ ht _ => ht)
      (grid_one _) (grid_one _) t u he hw hl
    have hl' := of_decide_eq_true (List.all_eq_true.mp hs _ ht')
    exact hl'
  apply (hv.shifts (by decide) path).early (by decide) t.ap hb t.first t.second
  · have := Nat.mul_le_mul_left b hi
    omega
  have := Nat.mul_le_mul_left b (show 137 ≤ N by omega)
  omega

theorem fifth (g : Routed P Q H z 2 3 81 27 24 9 3 1 3 2 8
    ⟨81,27,[(⟨81,27,19,6,27⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 27 = 9+6*l := s.rise
  obtain rfl : l = 3 := by omega
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (late_triple (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) rfl
    (Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem seventh (g : Routed P Q H z 2 3 81 27 33 12 3 1 3 2 8
    ⟨81,27,[(⟨81,27,16,5,27⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 27 = 12+5*l := s.rise
  obtain rfl : l = 3 := by omega
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (late_triple (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) rfl
    (Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem thirteenth (g : Routed P Q H z 2 3 81 27 51 18 3 1 3 2 8
    ⟨81,27,[(⟨81,27,10,3,27⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 27 = 18+3*l := s.rise
  obtain rfl : l = 3 := by omega
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (SideVanish.light (by decide))
    (by decide) (by decide) (by decide) (by decide) rfl
    (Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem seventeenth (g : Routed P Q H z 2 3 81 27 60 21 3 1 3 2 8
    ⟨81,27,[(⟨81,27,7,2,27⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 27 = 21+2*l := s.rise
  obtain rfl : l = 3 := by omega
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (SideVanish.light (by decide))
    (by decide) (by decide) (by decide) (by decide) rfl
    (Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel))

end J2.ThreeTwentyNine
