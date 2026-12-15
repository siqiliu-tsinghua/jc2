module

public import J2.FiveQuad.Light

/-! # The reverse-root bounds annihilate all three rows for any spectral shift -/

@[expose] public section
noncomputable section
namespace J2.FiveQuad
open Polynomial Residue Poles LightJet

variable {K : Type*} [Field K] {P Q R G U V T H : Plane K} {f A B : Polynomial K}
    {z a b t v J d : K} {m n i j k l N : ℕ} {w : K}

def Positions (A : Polynomial K) (a b : K) : Prop :=
  ∀ z k, 0 < k → A.rootMultiplicity z = k →
    k = 26 ∧ (z = a ∨ z = b) ∨ k = 52 ∧ z = a ∧ z = b

theorem positions (hd : A.natDegree = 52)
    (ho : ∀ w, 26 ∣ A.rootMultiplicity w) : ∃ a b, Positions A a b := by
  have hn : A ≠ 0 := by intro h; simp [h] at hd
  by_cases h : ∃ w, A.rootMultiplicity w = 52
  · obtain ⟨w,hw⟩ := h
    refine ⟨w,w,?_⟩
    intro z k hk he
    have : z = w := by
      by_contra hz
      have := Cover.two_orders hn hz
      omega
    exact .inr ⟨by rw [← he,this,hw],this,this⟩
  have small (w : K) (hw : 0 < A.rootMultiplicity w) : A.rootMultiplicity w = 26 := by
    have := ho w
    have := order_le_degree A w
    have := not_exists.mp h w
    omega
  by_cases h₁ : ∃ a b, a ≠ b ∧ 0 < A.rootMultiplicity a ∧ 0 < A.rootMultiplicity b
  · obtain ⟨a,b,hab,ha,hb⟩ := h₁
    refine ⟨a,b,?_⟩
    rintro z _ hz rfl
    refine .inl ⟨small z hz,?_⟩
    by_contra! hh
    have := three_orders hn hh.1 hh.2 hab
    rw [small a ha,small b hb] at this
    omega
  by_cases h₂ : ∃ a, 0 < A.rootMultiplicity a
  · obtain ⟨a,ha⟩ := h₂
    refine ⟨a,a,?_⟩
    rintro z _ hz rfl
    exact .inl ⟨small z hz,.inl (by by_contra hn; exact h₁ ⟨z,a,hn,hz,ha⟩)⟩
  exact ⟨0,0,fun z _ hz he => (h₂ ⟨z,he.symm ▸ hz⟩).elim⟩

theorem kill {u : ℤ} (hs : Positions (border P) a b)
    (hw : DoubleTests.Width P 130) (hg : Guard a b m m G)
    (ht : u = 5*m) (hv : WeightedPole P (invert 3 (m+m) G) 130 u z k) : False := by
  have hp := hw z k hv.pos hv.order
  rcases hs z k hv.pos hv.order with ⟨rfl,hz⟩|⟨rfl,rfl,rfl⟩
  · have hG : Deep z 1 m (invert 3 (m+m) G) := hz.elim
      (fun h => h.symm ▸ hg.left) (fun h => h.symm ▸ hg.right)
    apply hv.kill (by decide : 0 < 5) (by decide : 0 < 1) (by decide) _ hG
    · norm_num; omega
    intro e he
    have hh := hp _ he
    rw [wt_inward] at hh ⊢
    norm_num at hh ⊢
    omega
  · apply hv.kill (by decide : 0 < 5) (by decide : 0 < 2) (by decide) _ (hg.both rfl)
    · norm_num; omega
    intro e he
    have hh := hp _ he
    rw [wt_inward] at hh ⊢
    norm_num at hh ⊢
    omega

variable [CharZero K] [IsAlgClosed K]

theorem back (h : Data 2 3 13 8 26 3 P Q R f J) (h₀ : f.rootMultiplicity 0 = 1)
    (hp : Grid P 2 5 26) :
    ∃ a b : K, ∀ {G : Plane K} {m i : ℕ}, Guard a b m m G → i = m+16 →
      ∃ S, Piece P (G*Q) P S 52 128 ∧ entry S i 51 = 0 := by
  have ho := (h.outer_orders (by decide) (by decide) (by decide)
    (z := 0) (by omega) (by omega)).2
  have hw := DoubleTests.reverse_width h (by decide) (by decide) (by decide)
    (by decide) (z := 0) (by omega) (by omega) (by decide) hp (by decide) rfl
  have ht := top_of_mem h.table.first ho.vertex (by simp [wt_idx])
  have hd : ∀ w : K, 26 ∣ (border (invert 3 52 P)).rootMultiplicity w := by
    intro w
    change 2*13 ∣ (border (reindex (dir 1 ↑(3:ℕ)) (↑(2*26:ℕ)*↑(3:ℕ)) 1 P)).rootMultiplicity w
    rw [h.table.first.border_reindex]
    exact ho.orders (by decide) (by decide) (by decide) ht w
  obtain ⟨a,b,hs⟩ := positions (h.table.monic.invert h.table.first).border_degree hd
  refine ⟨a,b,?_⟩
  intro G m i hg hi
  refine DoubleTests.vanish h.table h.source (by decide) (by decide) (by decide) (by decide)
    (L := 130) rfl (H := 195) rfl hg.level ?_ 128
  exact fun _ _ hv => kill hs hw hg (by omega) hv

end J2.FiveQuad
