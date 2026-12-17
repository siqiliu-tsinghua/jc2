module

public import J2.Cover.Grid
public import J2.Residue.AllRoots
public import J2.OneThirtyTwo.Clock

/-! # Collecting a common coefficient on each three-cycle -/

@[expose] public section
noncomputable section
namespace J2.ThreeCycle
open Polynomial Residue

open OneThirtyTwo (cluster)
variable {K : Type*} [Field K] {P Q : Plane K} {u v α t x y : K} {i : ℕ}
    {xs ys : List K} {f : Polynomial K}

structure Cycle (u : K) (xs : List K) : Prop where
  ne : u ≠ 0
  length : xs.length = 3
  nodup : xs.Nodup
  roots : ∀ z ∈ xs, z^3 = u

theorem cycle [CharZero K] [IsAlgClosed K] (h : u ≠ 0) : ∃ xs, Cycle u xs := by
  classical
  have hm : (cluster u).Monic := monic_X_pow_sub_C _ (by decide)
  have hs : (cluster u).Separable := separable_X_pow_sub_C u (by norm_num) h
  have hn := (nodup_roots_iff_of_splits hm.ne_zero (IsAlgClosed.splits _)).mpr hs
  refine ⟨(cluster u).roots.toFinset.toList,h,?_,Finset.nodup_toList _,?_⟩
  · rw [Finset.length_toList,Multiset.toFinset_card_of_nodup hn,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots]
    exact natDegree_X_pow_sub_C
  intro z hz
  rwa [Finset.mem_toList,Multiset.mem_toFinset,mem_roots hm.ne_zero,IsRoot,cluster,
    eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at hz

theorem Cycle.disjoint (h : Cycle u xs) (g : Cycle v ys) (hn : u ≠ v) :
    (xs++ys).Nodup := by
  refine List.nodup_append.mpr ⟨h.nodup,g.nodup,?_⟩
  rintro z hz _ ht rfl
  exact hn ((h.roots _ hz).symm.trans (g.roots _ ht))

theorem Cycle.total_at {a b E F m N : ℕ} (h : Cycle u xs)
    (hp : Cover.Character a 3 E P) (hq : Cover.Character a 3 F Q)
    (hb : b*a ≡ 1 [MOD 3]) (he : E+i ≡ F+a [MOD 3]) (hm : 0 < m) (hi : i < N)
    (w : K → K) (hw : ∀ z ∈ xs, Value (center z P) (center z Q) m N i (w z)) (hx : x ∈ xs) :
    (xs.map w).sum = 3*w x := by
  have hn : x ≠ 0 := by intro hx'; exact h.ne ((h.roots _ hx).symm.trans (by simp [hx']))
  have hl : xs.map w = List.replicate xs.length (w x) := by
    rw [← List.map_const']
    apply List.map_congr_left
    intro z hz
    exact (Cover.agree hp hq (by decide) hb he hm hi hn ((h.roots _ hz).trans (h.roots _ hx).symm) (hw _ hx) (hw _ hz)).symm
  rw [hl,List.sum_replicate,h.length,nsmul_eq_mul,Nat.cast_ofNat]

theorem Cycle.total {r N : ℕ} (h : Cycle u xs) (hp : Cover.Character 2 3 0 P)
    (hq : Cover.Character 2 3 0 Q) (hr' : 0 < r) (hi : i < N) (he : i ≡ 2 [MOD 3]) (w : K → K)
    (hw : ∀ z ∈ xs, Value (center z P) (center z Q) r N i (w z)) (hx : x ∈ xs) :
    (xs.map w).sum = 3*w x := by
  exact h.total_at hp hq (b := 2) (by decide) (by simpa using he) hr' hi w hw hx

theorem collect [IsAlgClosed K] {r N : ℕ} (a : Cycle u xs) (b : Cycle v ys) (hn : u ≠ v)
    (hp : border P = C α*f^r) (ha : α ≠ 0) (hf : f.Monic) (hd : f.natDegree = 6)
    (hr : ∀ z ∈ xs++ys, f.rootMultiplicity z = 1)
    (cp : Cover.Character 2 3 0 P) (cq : Cover.Character 2 3 0 Q)
    (h : AtIndex P Q (r*6) N i t) (hr' : 0 < r) (hi : i < N) (he : i ≡ 2 [MOD 3])
    (hx : x ∈ xs) (hy : y ∈ ys) :
    ∃ p q, Value (center x P) (center x Q) r N i p ∧
      Value (center y P) (center y Q) r N i q ∧ t = 3*(p+q) := by
  obtain ⟨w,hw,hl⟩ := h.all_roots (r := r) (m := 6) hp ha hf hd hr'
    (by decide) hi (a.disjoint b hn) (by intro z hz; rw [hr z hz]; decide) (by
      rw [List.map_congr_left hr,List.map_const',List.length_append,a.length,b.length]
      decide)
  have h₀ (z : K) (hz : z ∈ xs++ys) : Value (center z P) (center z Q) r N i (w z) := by
    simpa only [hr z hz,mul_one] using hl z hz
  have h₁ (z : K) (hz : z ∈ xs) := h₀ z (List.mem_append_left _ hz)
  have h₂ (z : K) (hz : z ∈ ys) := h₀ z (List.mem_append_right _ hz)
  refine ⟨_,_,h₁ x hx,h₂ y hy,?_⟩
  rw [← hw,List.map_append,List.sum_append,a.total cp cq hr' hi he w h₁ hx,
    b.total cp cq hr' hi he w h₂ hy,mul_add]

end J2.ThreeCycle
