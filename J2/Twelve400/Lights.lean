module

public import J2.Twelve400.Light
public import J2.Twelve400.Ceiling
public import J2.Residue.RootSum
public import J2.Orbit360.Wheel

/-! # Reading the light residues against arbitrary multipliers -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Poles Cluster GD

variable [CharZero K] [IsAlgClosed K]

open scoped Classical
open Minors

structure Axis (P Q R : Plane K) (f : K[X]) (J : K) (k : ℕ) : Prop where
  data : Data 3 4 20 4 20 6 P Q R f J
  high : 12 ≤ k
  low : k < 20
  root : f.rootMultiplicity 0 = k
  light : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 4

def QuietAt (P Q : Plane K) (f : K[X]) (i : ℕ) : Prop :=
  ∀ z ∈ f.roots.toFinset, z ≠ 0 → ∀ j,
    Value (center z P) (y K^j*center z Q) (3*f.rootMultiplicity z) 1024 i 0

theorem Axis.local_read (h : Axis P Q R f J k)
    (hi : i < 30) (hq : ∀ n < i, QuietAt P Q f n)
    (hz : z ∈ f.roots.toFinset) (hn : z ≠ 0) :
    ∃ v : K, (v ≠ 0 → 3 ≤ f.rootMultiplicity z) ∧
      ∀ G : Plane K, Value (center z P) (G*center z Q)
        (3*f.rootMultiplicity z) 1024 i ((border G).eval 0*v) := by
  have g := h.data
  have ha := (root_mem g.monic.ne_zero).mp hz
  have hb := h.light z hn
  have he : (border P).rootMultiplicity z = 3*f.rootMultiplicity z := by
    rw [g.first,order_pow g.monic.ne_zero]
  have hm : 0 < 3*f.rootMultiplicity z := by omega
  have h₀ := RatioMoment.before (P := P) (Q := Q) (m := 60) (N := 1024) (i := 0)
    (by simp) (by decide) (by rw [g.first];exact g.monic.pow 3)
    (by rw [g.first,natDegree_pow,g.degree]) (by decide) hm he
  have hh : RatioMoment.Before (center z P) (center z Q) (3*f.rootMultiplicity z) 1024 i :=
    ⟨h₀.base,fun n hl => hq n hl z hz hn⟩
  obtain ⟨_,B,T,ht,hB,_⟩ := hh.base 0
  rw [pow_zero,one_mul] at ht
  have hs := g.source.centered z
  have hc : (4:ℤ)*↑(3*f.rootMultiplicity z:ℕ) ≤ ↑(3*20:ℕ) := by omega
  have hu : Value (center z P) (center z Q) (3*f.rootMultiplicity z) 1024 i
      (entry T i (3*f.rootMultiplicity z-1)) := ⟨_,_,ht,hB,rfl⟩
  refine ⟨_,?_,before_eval hh hu (fun j hj => before_rank hh hm (d := 6)
    (by omega) hs hc (by omega) ?_ hj)⟩
  · intro hw
    have hw' := ht.weight hm hB (by omega : i+2*(3*20) < 1024) hw hs hc
    have hh' := mul_le_mul_of_nonneg_right (show (↑(3*20:ℕ):ℤ)+i-↑(4*20:ℕ) ≤ 9 by omega)
      (Int.natCast_nonneg (3*f.rootMultiplicity z))
    omega
  have hh' := mul_le_mul_of_nonneg_right
    (show (2:ℤ)*↑(3*20:ℕ)+(i+i)-2*↑(4*20:ℕ) ≤ 18 by omega)
    (Int.natCast_nonneg (3*f.rootMultiplicity z))
  omega

omit [CharZero K]

theorem Axis.few (h : Axis P Q R f J k) {S : Finset K}
    (hs : S ⊆ f.roots.toFinset) (hz : 0 ∉ S)
    (hu : ∀ z ∈ S, 3 ≤ f.rootMultiplicity z) : S.card ≤ 2 := by
  have hm := h.high
  have hh : insert 0 S ⊆ f.roots.toFinset := by
    exact Finset.insert_subset (by rw [root_mem h.data.monic.ne_zero,h.root];omega) hs
  have ht := Finset.sum_le_sum_of_subset hh (f := f.rootMultiplicity)
  rw [Finset.sum_insert hz,h.root,degree_sum,h.data.degree] at ht
  have hw := Finset.sum_le_sum hu
  rw [Finset.sum_const,smul_eq_mul] at hw
  omega

theorem Axis.separate (h : Axis P Q R f J k) (w : K → K)
    (hp : ∀ z ∈ f.roots.toFinset, z ≠ 0 → w z ≠ 0 → 3 ≤ f.rootMultiplicity z)
    (hs : ∀ n < 2, (∑ z ∈ f.roots.toFinset.erase 0, z^(j+n)*w z) = 0)
    (hz : z ∈ f.roots.toFinset) (hn : z ≠ 0) : w z = 0 := by
  let S := (f.roots.toFinset.erase 0).filter (fun z => w z ≠ 0)
  have hm (x : K) (hx : x ∈ S) : x ≠ 0 ∧ x ∈ f.roots.toFinset ∧ w x ≠ 0 := by
    simp only [S,Finset.mem_filter,Finset.mem_erase] at hx
    exact ⟨hx.1.1,hx.1.2,hx.2⟩
  have ht : S.card ≤ 2 := h.few (fun x hx => (hm x hx).2.1)
    (fun hx => (hm 0 hx).1 rfl) (fun x hx => hp _ (hm x hx).2.1 (hm x hx).1 (hm x hx).2.2)
  by_contra hw
  have hz' : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn,hz⟩,hw⟩
  apply mul_ne_zero (pow_ne_zero j hn) hw
  apply Orbit360.moments_zero (h := id) (v := fun x => x^j*w x) hz' (Set.injOn_id _)
  intro n hN
  rw [← hs n (by omega)]
  refine (Finset.sum_congr (s₂ := S) rfl (g := fun x => x^(j+n)*w x) ?_).trans ?_
  · intro x _
    simp only [id_eq,pow_add]; ring
  exact Finset.sum_subset (Finset.filter_subset _ _) (fun x hx he => by
    simp [show w x = 0 by by_contra h';exact he (Finset.mem_filter.mpr ⟨hx,h'⟩)])

end J2.Twelve400
