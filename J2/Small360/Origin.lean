module

public import J2.Small360.Choices
public import J2.Poles.SideFace

/-! # The first split at the distinguished point -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q U V H T : Plane K} {z J : K} {f L : K[X]}
    {a b d e k m n i v M B D c r s : ℕ}

/-- At zero the next face is already present in the path. -/
structure Origin (P Q : Plane K) (D c m a v : ℕ) : Prop where
  chart : Chart P Q 2 3 D c m
  cut : Cut 2 3 D c m a 1 (5*v) (4*v)
  first : Bound (inward a 1) P (-((a:ℤ)*(2*m:ℕ)))
  second : Bound (inward a 1) Q (-((a:ℤ)*(3*m:ℕ)))
  order : (col (front P (2*m) a 1)).rootMultiplicity 0 = 2
  degree : (col (front P (2*m) a 1)).natDegree = 2*m
  mixed : ∀ t : K, (col (front P (2*m) a 1)).rootMultiplicity t ≠ 2*m

namespace Origin
variable (h : Origin P Q D c m a v)
include h

theorem ray :
    ∃ t : Ray P (↑(2*D:ℕ)) c (border P), t.z = 0 ∧ t.a = a ∧ t.b = 1 ∧
      t.A = (↑(2*(5*v):ℕ)) ∧ t.d = ↑(4*v:ℕ) ∧ t.p = col (front P (2*m) a 1) := by
  have hg := h.chart
  have hp := hg.dp
  have hk := hg.kp
  have ht := h.cut
  have hu := ht.weight
  have hv := ht.source
  have ha := ht.ap
  have hd := h.degree
  refine ⟨⟨0,y K,by simp,by simp [y],a,1,↑(2*(5*v):ℕ),↑(4*v:ℕ),_,
    by omega,by decide,by have := ht.dp; omega,by omega,
    ?_,?_,?_,?_,?_,?_,?_,by have := ht.ep; omega⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rw [subst_id]
    exact ht.layer hg.first h.first
  · rw [hd]
    push_cast
    have hu' := congrArg (Nat.cast : ℕ → ℤ) hu
    push_cast at hu'
    linear_combination 2*hu'
  · omega
  · rw [row_order_zero,hg.first.ord,hd]
  · rw [hd]
    exact h.mixed
  · omega
  · have hh := hg.heavy
    have h₀ : 2*(5*v)*c < 2*D*(4*v) := by
      have he' := Nat.mul_lt_mul_of_pos_left hh ha
      have hd' := congrArg (· * c) hu
      have hc' := congrArg (D * ·) hv
      nlinarith only [he',hd',hc']
    exact_mod_cast h₀

variable [CharZero K] [IsAlgClosed K]

theorem ratio (t : Ray P (↑(2*D:ℕ)) c (border P))
    (tn : ¬ t.A ∣ t.d*2) (td : t.p.natDegree = 10)
    (tp : ∀ z : K, 2 ∣ t.p.rootMultiplicity z) : 5*t.d = 2*t.A := by
  obtain ⟨s,_,_,_,hw,hd,hp⟩ := h.ray
  exact equal_ratios s t (finish_ray s h.chart rfl rfl rfl)
    (finish_ray t h.chart rfl rfl rfl) (by rw [hd,hw]; omega) (by rw [hp,h.order]) tn td tp

theorem select (hp : Position D c)
    (g : Chart (center z P) (center z Q) 2 3 D c 5)
    (path : Shifts 2 3 c 5 (center z P) (center z Q) U V)
    (h' : Chart U V 2 3 D c 5)
    (w : Tie U V 2 3 5 b i) (u : Cut 2 3 D c 5 b i d e)
    (s : Split U V H 2 3 5 b i) (hm : ∀ z : K, (col H).rootMultiplicity z ≠ 5)
    (hl : (⟨b,i,d,e,(col H).rootMultiplicity 0,masses L⟩ : Choice) ∈ live 2 3 D c 5 0 1 5) :
    D = 20 ∧ c = 13 ∧ b = 1 ∧ i = 1 ∧ d = 15 ∧ e = 12 ∨
    D = 45 ∧ c = 15 ∧ b = 7 ∧ i = 1 ∧ d = 10 ∧ e = 8 ∨
    D = 10 ∧ c = 5 ∧ b = 1 ∧ i = 1 ∧ d = 5 ∧ e = 4 := by
  obtain ⟨t,_,_,_,ht,he,hf⟩ := split_ray g path h' w u s hm
  obtain ⟨x,hx,hs⟩ := split_power s
  obtain ⟨hn,hy⟩ := hp.choice hl
  have ht' : ¬ t.A ∣ t.d*2 := by
    rw [ht,he,mul_comm (e:ℤ)]
    intro h₀
    have hc : 2*d ∣ 2*e := by exact_mod_cast h₀
    exact hn ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hc)
  have hd : t.p.natDegree = 10 := by
    rw [hf,hs,natDegree_C_mul hx,natDegree_pow,s.degree w.bp]
  have hy' := h.ratio t ht' hd (fun z => by
    rw [hf,hs,order_square hx (s.col_ne w.bp)]; exact dvd_mul_right _ _)
  apply hy
  omega

end Origin

end J2.Small360
