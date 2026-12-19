module

public import J2.ThreeEightyNine.EightBox
public import J2.Octuple.Moments
public import J2.Eight351.Column

/-! # The triple forces a large orbit on the first proper exterior face -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel Octuple

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {p n : ℕ}

open scoped Classical

omit [CharZero K] [IsAlgClosed K] in
theorem trio (h0 : f.rootMultiplicity 0 = 1)
    (hm : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (ht : (group f 8).card = 3) : ∃ z w u, Trio f z w u := by
  obtain ⟨z,w,u,hzw,hzu,hwu,he⟩ := Finset.card_eq_three.mp ht
  have hh (i : K) : i ∈ [z,w,u] ↔ f.rootMultiplicity i = 8 := by
    rw [← mem_group (by decide : 0 < 8),he]
    simp
  have hz : f.IsRoot 0 := by
    by_contra h
    rw [rootMultiplicity_eq_zero h] at h0
    contradiction
  refine ⟨z,w,u,hz,?_,fun i hi => (hh i).mp hi,fun i hi => (hm i).resolve_right (mt
    (hh i).mpr hi)⟩
  rw [List.nodup_cons,hh,h0]
  simp [hzw,hzu,hwu]

theorem Split.large (s : Split P p n) (h : Board P Q R f J) (hT : Rows P Q T)
    (hd : Lead T 3) (hn : n ≠ 1) :
    ∃ z ≠ (0:K), 66-6*p ≤ 3*(faceCol (dir p 1) 66 P).rootMultiplicity z := by
  obtain ⟨i,F,c,V,M,t,hs,hc,hi,ha,ht⟩ := s.tilt h hT hd (by decide) (by decide)
  have hp := s.pos
  have hpos := s.count
  have hw : p*n ≤ 10 ∧ 5*(66-6*(p*n)) < 4*(66-6*p) := by
    rcases s.cases with h'|⟨rfl,h'⟩|⟨h',rfl⟩ <;> omega
  let k := 66-6*(p*n)
  have hdeg : 66 = k+6*(p*n) := by omega
  have hU : Bound (dir p 1) P 66 := s.level
  have hord : (border (reindex (dir p 1) 66 1 P)).rootMultiplicity 0 = k := by
    rw [hU.border_reindex]
    exact Nat.eq_sub_of_add_eq s.order
  rw [hdeg] at t
  obtain ⟨z,hz,he⟩ := t.third_site (by omega) (by omega) hw.2 hs (by rwa [← hdeg]) hi
    (I := (Fin.val : Fin 3 → ℕ)) (J := Fin.val) (fun r => by omega) (fun r => by omega)
    ha ht hord
  rw [hU.border_reindex] at he
  exact ⟨z,hz,he⟩

theorem Split.remaining (s : Split P p n) (h : Board P Q R f J) (hT : Rows P Q T)
    (hd : Lead T 3) (hn : n ≠ 1) :
    (p = 2 ∧ 3 ≤ n ∧ n ≤ 5) ∨ (p = 5 ∧ n = 2) := by
  obtain ⟨z,hz,he⟩ := s.large h hT hd hn
  have hu := s.cap h hz
  have := s.cases
  omega

structure Three (P Q R : Plane K) (T : ℕ → Plane K) (f : K[X]) (J : K) (p n : ℕ) : Prop
    extends Board P Q R f J where
  base : f.rootMultiplicity 0 = 1
  low : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8
  sites : (group f 8).card = 3
  rows : Rows P Q T
  split : Split P p n
  lead : Lead T 3
  first_zero : ¬ Lead T 1
  second_zero : ¬ Lead T 2
  remaining : (p = 2 ∧ 3 ≤ n ∧ n ≤ 5) ∨ (p = 5 ∧ n = 2)

set_option maxHeartbeats 800000 in
theorem Board.three (g : Board P Q R f J) (h0 : f.rootMultiplicity 0 = 1)
    (hm : ∀ z, f.rootMultiplicity z ≤ 1 ∨ f.rootMultiplicity z = 8)
    (ht : (group f 8).card = 3) :
    ∃ U V D T p n, Three U V D T f J p n := by
  obtain ⟨z,w,u,hs⟩ := trio h0 hm ht
  obtain ⟨U,V,D,T,p,n,h,hT,s,h₁,h₂,h₃⟩ := g.outside hm
  have hl : Lead T 3 := three_lead (n:=33) (T:=T) h.toFace hs hT
  exact ⟨U,V,D,T,p,n,⟨h,h0,hm,ht,hT,s,hl,h₁,h₂,s.remaining h hT hl (h₃ hl)⟩⟩

end J2.ThreeEightyNine.Eights
