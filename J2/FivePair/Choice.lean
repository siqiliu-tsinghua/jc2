module

public import J2.FivePair.Three
public import J2.TwoEighty.Single

/-! # Five successive tests covering every reverse configuration -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

def Capped (P : Plane K) (m E : ℕ) : Prop :=
  ∀ b : K, (faceCol (dir 1 1) m P).rootMultiplicity b ≤ 2*E ∧
    ((faceCol (dir 1 1) m P).rootMultiplicity b = 2*E → b = 0)

def Hills (P : Plane K) (m E : ℕ) : Prop :=
  Level (dir 2 1) P m ∨ Capped P m E

variable [CharZero K] [IsAlgClosed K]

theorem choose (h : Data r s 4 3 12 1 P Q R f J) (hz : 0 < f.rootMultiplicity z)
    (hu : f.rootMultiplicity z < 12) :
    ∃ U V W, Data r s 4 3 12 1 U V W f J ∧ Hills U (r*12) (r*4) := by
  obtain ⟨U,V,W,g,ht⟩ := h.triple_choice (by decide) (by decide) rfl hz hu
  refine ⟨U,V,W,g,ht.imp_left ?_⟩
  have ho := (g.outer_orders (by decide) (by decide) (by decide) hz hu).2
  exact fun hp => ho.half_of_triple (by ring) hp g.equation g.jn (by decide : 0 < 3)
    (by rw [Nat.sub_add_cancel g.bound,add_mul])

theorem small_bound (h : Data r s 4 3 12 1 P Q R f J) (hz : 0 < f.rootMultiplicity z)
    (hu : f.rootMultiplicity z < 12) (b : K)
    (hb : (faceCol (dir 1 1) (↑(r*12:ℕ)) P).rootMultiplicity b = r*4) :
    Bound (inward 1 1) (center b (invert 1 (r*12) P)) (-(↑(r*4:ℕ):ℤ)) := by
  have t := h.shear (l := 1) (by decide) le_rfl b
  have ht := (t.outer_orders (by decide) (by decide) (by decide) hz hu).2
  unfold invert
  rw [← reindex_shear (l := 1) (by decide)]
  apply inward_of_cap (ht.cap_small (by ring) t.table.first ?_) (by omega)
  have := ht.ep
  rw [OuterOrders.diagonal_shift (show Level (dir 1 1) P _ from h.table.first) b
    (by rw [zero_add,hb]; omega),zero_add,hb]

theorem deep (h : OuterOrders P m E) (hm : m = 3*E)
    (hp : Level (dir 2 1) P m) : TripleFourSide P m E := by
  have he := h.ep
  rcases h.endpoint (k := 2) le_rfl (by omega) hp with ho|ho
  · have hv := zero_mono hp h.vertex (by decide) (by decide) (by simpa using ho)
    exact .inl (h.third_of_half hm hp hv)
  exact .inr (.inl ⟨hp,h.half_pair hm hp ho⟩)

theorem tests (g : Data 4 5 4 3 12 1 P Q R f J) (hz : f.rootMultiplicity 0 = 5)
    (h : Hills P 48 16) (hj : j < 5) (N : ℕ) :
    Test P Q 48 N 6 j := by
  have ho := (g.outer_orders (by decide) (by decide) (by decide)
    (z := 0) (by omega) (by omega)).2
  have common : TripleFourSide P 48 16 → Test P Q 48 N 6 j :=
    fun s => triple_tests (by decide) g.table g.source (by decide) (by decide) rfl rfl
      (q := 4) rfl (by decide) s (h := 2) le_rfl (by omega) N
  rcases h with hp|hp
  · exact common (deep ho rfl hp)
  by_cases hj' : j ≤ 2
  · apply Test.plain
    apply probe (by decide) g.table g.source (by decide) (by decide) rfl rfl (q := 4)
      rfl (by decide) (h := 2) le_rfl (b := 1) le_rfl (by decide) g.table.first
      ((bound_y _ _).pow _) ((bound_y _ _).pow _) _ N
    refine .inr ⟨by decide,?_⟩
    rcases hj'.eq_or_lt with rfl|hj'
    · refine .inr ⟨rfl,fun b => ?_⟩
      rw [Nat.cast_one,power_face]
      exact ⟨(hp b).1,fun he => by rw [(hp b).2 he]; simp⟩
    exact .inl (by omega)
  obtain ⟨i,rfl⟩ : ∃ i, j = i+3 := ⟨j-3,by omega⟩
  have hs := small_bound g (z := 0) (by omega) (by omega)
  by_cases h₀ : (faceCol (dir 1 1) 48 P).rootMultiplicity 0 = 32
  · obtain ⟨b,hb,h₁⟩ := ho.small_root rfl g.table.first h₀
    by_cases hl : Bound (axis 0) P 16
    · apply common
      refine .inr (.inr ⟨b,hb,h₀,h₁,?_,hs b h₁⟩)
      rw [center,map_zero,add_zero,subst_id]
      exact inward_of_cap hl (by decide)
    obtain ⟨a,ha⟩ := half ho rfl g.table.first h₀ hl
    exact pair_test g.table g.source (by decide) (by decide) (by decide) rfl rfl
      (q := 4) rfl (by omega) hb h₀ h₁ ha (hs b h₁) N
  refine three_test g.table g.source (by decide) (by decide) (by decide) rfl rfl
    (q := 4) rfl (by omega) (fun z hz => ?_) N
  have ht : Top (dir 1 1) P 48 := top_of_mem (by simpa [Level] using g.table.first)
    ho.vertex (by simp [wt_idx])
  have hd := ho.orders (by decide) (by decide) (by decide) ht z
  have hne : (faceCol (dir 1 1) 48 P).rootMultiplicity z ≠ 32 := by
    intro he
    rw [(hp z).2 he] at he
    exact h₀ he
  have hz' : 0 < (faceCol (dir 1 1) 48 P).rootMultiplicity z := hz
  have hle : (faceCol (dir 1 1) 48 P).rootMultiplicity z ≤ 32 := (hp z).1
  have hd' : 16 ∣ (faceCol (dir 1 1) 48 P).rootMultiplicity z := hd
  have hh : (faceCol (dir 1 1) 48 P).rootMultiplicity z = 16 := by omega
  exact ⟨hh,hs z hh⟩

end J2.FivePair
