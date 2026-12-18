module

public import J2.Eight360.Split
public import J2.CommonRow.Compatible

/-! # Four ramified paths with a single marked octuple site -/

@[expose] public section
noncomputable section
namespace J2.Eight360
open Polynomial Poles Residue
open scoped Classical

open Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem late_triple {c : ℕ} (hc : c ≤ 15)
    (hs : (live 2 3 30 c 30 0 1 3).all (fun t => decide (31*t.b < 4*t.a)) = true) :
    SideVanish K 2 3 30 c 3 31 := by
  intro U V k i N w hk hi hn h hv
  have ht := h.heavy
  obtain rfl : k = 3 := by
    have := Nat.mul_le_mul_right k hc
    omega
  obtain ⟨R,S,a,b,d,e,path,g,t,u,hh⟩ := h.resolve
  have hD := u.weight
  have hb := u.bp
  have ha : 31*b < 4*a := by
    rcases hh with he|⟨he,L,hw,hl⟩
    · have he' := u.critical_eq he g.bound (by decide)
      have := Nat.mul_le_mul_left b (show 135 ≤ (2+3)*30-c by omega)
      omega
    obtain ⟨_,_,ht'⟩ := Cluster.split g (show Parent R 2 30 30 from fun _ _ ht _ => ht)
      (grid_one _) (grid_one _) t u he hw hl
    have hl' := of_decide_eq_true (List.all_eq_true.mp hs _ ht')
    exact hl'
  apply (hv.shifts (by decide) path).early (by decide) t.ap hb t.first t.second
  · have := Nat.mul_le_mul_left b hi
    omega
  have := Nat.mul_le_mul_left b (show 152 ≤ N by omega)
  omega

theorem track6 (g : Routed P Q H z 2 3 90 30 24 9 3 1 3 2 8
    ⟨90,6,[(⟨90,30,22,7,6⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 30 = 9+7*l := s.rise
  obtain rfl : l = 3 := by omega
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (late_triple (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) rfl
    (Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem track13 (g : Routed P Q H z 2 3 90 30 33 12 3 1 3 2 8
    ⟨90,30,[(⟨90,30,19,6,30⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 30 = 12+6*l := s.rise
  obtain rfl : l = 3 := by omega
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl side_triple
    (by decide) (by decide) (by decide) (by decide) rfl
    (Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem track51 (g : Routed P Q H z 2 3 90 30 51 18 3 1 3 2 8
    ⟨90,30,[(⟨90,30,13,4,30⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 30 = 18+4*l := s.rise
  obtain rfl : l = 3 := by omega
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (SideVanish.light (by decide))
    (by decide) (by decide) (by decide) (by decide) rfl
    (Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel))

theorem track63 (g : Routed P Q H z 2 3 90 30 60 21 3 1 3 2 8
    ⟨90,30,[(⟨90,30,10,3,30⟩,[3])]⟩) : False := by
  obtain ⟨_,_,hp⟩ := g.legs
  obtain ⟨L,l,s⟩ := hp.head.realize
  have hh : 30 = 21+3*l := s.rise
  obtain rfl : l = 3 := by omega
  exact TwoFiftyTwo.exclude_at_equality g.toBranch s g.centered (d := 1)
    (by decide) rfl rfl (SideVanish.light (by decide))
    (by decide) (by decide) (by decide) (by decide) rfl
    (Eightfold.mark g.toBranch (by decide) (by decide) (by decide +kernel))

end J2.Eight360
