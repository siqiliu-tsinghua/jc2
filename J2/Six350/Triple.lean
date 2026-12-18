module

public import J2.Six350.Split

/-! # A common trace reduction at the two mirrored triple points -/

@[expose] public section
noncomputable section
namespace J2.Six350
open Polynomial Poles Residue Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V : Plane K} {f : K[X]} {z J w t : K}

structure Triple (r a d e : ℕ) (U V H : Plane K) (z : K) : Prop where
  chart : Chart U V r 7 10 4 6
  tie : Tie U V r 7 6 a 2
  cut : Cut r 7 10 4 6 a 2 d e
  split : Split U V H r 7 6 a 2
  nz : z ≠ 0
  pos : (col H).rootMultiplicity z = 3
  neg : (col H).rootMultiplicity (-z) = 3

variable {r a d e : ℕ}

theorem triple (hr : r = 2 ∨ r = 5)
    (hlive : live r 7 10 4 10 0 1 6 = [⟨a,2,d,e,0,[3]⟩])
    (h : Data r 7 10 4 10 6 P Q R f J) (p : TwoHundred.Positions f w t) :
    ∃ U V H z, Shifts r 7 4 6 (center w P) (center w Q) U V ∧ Triple r a d e U V H z := by
  obtain ⟨U,V,H,path,g,t,u,s,L,ho,hl⟩ := resolve_six
    (hr.imp_right (fun h => Or.inr h)) hlive h p
  obtain ⟨z,hz,hz'⟩ := Cluster.realize (s.col_ne t.bp) ho (show 3 ∈ Opposite.masses L by simp [hl])
  refine ⟨_,_,_,_,path,g,t,u,s,hz,hz',?_⟩
  rw [← GD.unit_order (s.col_ne t.bp),ho.order (neg_ne_zero.mpr hz),neg_sq,
    ← ho.order hz,GD.unit_order (s.col_ne t.bp),hz']

omit [IsAlgClosed K] in
theorem Triple.nonzero {p i j : ℕ} (l : Triple r a d e U V H z)
    (hv : Value V (U^p) 42 500 i 0) (ha : Odd a) (hj : j < 600) (hj' : Odd j)
    (hi : j+a*(r*6*p) = 2*i+a*41) (hn : a*42+(a*(r*6*p)+600) ≤ 2*500)
    (terminal : ∀ {P Q : Plane K} {f : K[X]} {J : K}, Face r 7 d e 6 P Q f J →
      f.rootMultiplicity z = 3 → Value (center z Q) (center z (P^p)) 21 600 j 0 → False) :
    False := by
  obtain ⟨P,Q,J,hf,hp,hq,ht⟩ := mirrored l.chart l.tie l.cut l.split hv ha hi hn
  have hn := l.split.col_ne l.tie.bp
  have h₁ := (GD.unit_order hn z).trans l.pos
  have h₂ := (GD.unit_order hn (-z)).trans l.neg
  have h₀ := (neg_ne_self.mpr l.nz).symm
  obtain ⟨v,hs,hw⟩ := ht.all_roots (c := 1) (r := 7)
    (by rw [map_one,one_mul]; exact hf.second) one_ne_zero hf.monic hf.degree
    (by decide) (by decide) hj (show [z,-z].Nodup by simp [h₀])
    (by intro y hy; simp at hy; rcases hy with rfl|rfl <;> omega) (by simp [h₁,h₂])
  have h₃ := hw z (by simp)
  have h₄ := hw (-z) (by simp)
  rw [h₁] at h₃
  rw [h₂] at h₄
  have hq' := h₃.paired h₄ hq (by rw [map_pow,hp]) (by decide) (by decide)
    hj hj'
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,← hq'] at hs
  rw [show v z = 0 by linear_combination hs/2] at h₃
  exact terminal hf h₁ h₃

end J2.Six350
