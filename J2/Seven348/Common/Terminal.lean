module

public import J2.Seven348.Common.Observe
public import J2.Seven348.Common.Obstructions

/-! # The first displacement reaches the horizontal limit -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Common
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W Z : Plane K} {f : K[X]} {z r J : K}
    {m k l n a b d i j E F N p q : ℕ} {I H : Fin n → ℕ} {M : ℕ → K[X]} {c : ℤ} {w : Weight}
open Minors

/-- An eight-unit displacement on the first outward face already
accounts for the whole horizontal width. -/
theorem terminal (h : Pair P Q R f J) (hm : Mass f n) (hp : 1 ≤ p)
    (he : 8*p+k = 48) (ht : Top (dir p 1) P 48)
    (ho : (faceCol (dir p 1) 48 P).rootMultiplicity 0 = k) :
    Bound (axis 0) P 8 := by
  by_contra hn
  obtain ⟨hu,t,hd,hz⟩ := next_split h hp he ht ho hn
  have hl : Level (dir p 1) P 48 := by
    unfold Level
    rw [dir_one,mul_one]
    exact ht.bound
  have hb : (p = 1 ∧ 5*p-1 = 4 ∧ k = 40) ∨ (p = 2 ∧ 5*p-1 = 9 ∧ k = 32) := by omega
  obtain ⟨c,hc,hs,M,tm,ha⟩ := observe h hm hl hb
  have hh := hl.faceCol_degree (guides h).2.vertex (by simp; omega) (by simp)
  change (faceCol (dir p 1) 48 P).natDegree = 48 at hh
  let U := reindex (dir p 1) 48 1 P
  have hv : border U = faceCol (dir p 1) 48 P := ht.bound.border_reindex _
  have hu' (z : K) (h0 : z ≠ 0) : (border U).rootMultiplicity z ≤ 8 := by
    rw [hv]
    have hg : Gaps p (faceCol (dir p 1) 48 P) :=
      reduced_gaps (Nat.coprime_one_left p) (by decide : (0:ℤ) < 1) (by simp) (by simp)
    have := hg.mass (ht.faceCol_ne (by simp; omega)) h0
    rcases hb with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩ <;> omega
  obtain ⟨d,j,D,A,I,H,t',hh',hi,hh'',ha',hn',h₁,h₂⟩ :=
    concentrate (l := 48-k) (by omega) (by omega) (by omega) hc hs tm
      (by rw [hv,ho]) hu' hm.size (by omega) ha
  have ht' : faceCol (dir (p+1) 1) 56 P ≠ 0 := t.faceCol_ne (by simp; omega)
  have hu'' (z : K) : 8 ∣ (faceCol (dir (p+1) 1) 56 P).rootMultiplicity z :=
    (guides h).2.orders (by simp) (by simp; omega) (by simp; omega) t z
  rcases hb with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩
  · obtain ⟨hw,hf⟩ := second_face (k := 40) (b := 2) ht.bound t.bound (.inl ⟨rfl,rfl,rfl⟩)
    have hg : Gaps 2 (faceCol (dir (↑(1:ℕ)+1) 1) 56 P) := faceCol_gaps (by decide) (by decide) _ _
    obtain ⟨z,_,hv₁,hv₂⟩ := hg.order_at_zero ht' (by omega)
    exact second40 t' hs hc hn' hh' hi hh'' ha' (h₁ rfl) hw (z := z)
      (by erw [hf]; exact hv₁) (by erw [hf]; omega) (by erw [hf]; exact hu'' _)
  obtain ⟨hw,hf⟩ := second_face (k := 32) (b := 3) ht.bound t.bound (.inr ⟨rfl,rfl,rfl⟩)
  apply second32 t' hs hc hn' hh' hi hh'' ha' (h₂ rfl) hw (by erw [hf];exact ht')
  intro z
  erw [hf]
  have hg : Gaps 3 (faceCol (dir (↑(2:ℕ)+1) 1) 56 P) :=
    reduced_gaps (Nat.coprime_one_left 3) (by decide : (0:ℤ) < 1) rfl rfl
  by_cases hz' : z = 0
  · subst z
    obtain ⟨w,_,hv₁,hv₂⟩ := hg.order_at_zero ht' (by omega)
    have := Nat.le_of_dvd hv₁ (hu'' w)
    omega
  have := hg.order_bound hz'
  have := hu'' z
  omega

end J2.Seven348.Common
