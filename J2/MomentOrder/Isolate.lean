module

public import J2.MomentOrder.Separate
public import J2.Residue.Prepare

/-! # Extracting every local moment from a finite number of tests -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q R S : Plane K} {f g : K[X]}
    {m n k d p q i j N E F γ E' F' : ℕ} {c : ℤ} {v z : K}

open scoped Classical

theorem no_reading {s : Finset K} {a : K → ℕ → K} {μ : K → ℕ}
    (hz : z ∈ s) (hp : p ≤ d) (hd : ∑ t ∈ s, μ t ≤ d)
    (hb : ∀ t ∈ s, ∀ q ≤ d, μ t ≤ q → a t q = 0)
    (hw : ∀ g : K[X], g.natDegree < d →
      (∑ t ∈ s, ∑ q ∈ Finset.range (d+1), (g.comp (X+C t)).coeff q*a t q) = 0) :
    a z p = 0 := by
  by_contra hn
  let j := Nat.findGreatest (fun q => a z q ≠ 0) d
  have hj : j ≤ d := Nat.findGreatest_le _
  have he : a z j ≠ 0 := Nat.findGreatest_spec (P := fun q => a z q ≠ 0) hp hn
  let l t := if t = z then j+1 else μ t
  have hle : ∑ t ∈ s, l t ≤ d := by
    refine le_trans (Finset.sum_le_sum ?_) hd
    intro t _
    dsimp [l]
    split
    · subst t; exact Nat.lt_of_not_ge fun hh => he (hb z hz j hj hh)
    exact le_rfl
  refine hle.not_gt (separate hz hj he (show l z = j+1 by simp [l]) ?_ hw)
  intro t ht q hq hl
  by_cases h : t = z
  · subst t
    rw [show l z = j+1 by simp [l]] at hl
    by_contra hn
    exact (show q ≤ j from Nat.le_findGreatest hq hn).not_gt hl
  exact hb t ht q hq (by simpa [l,h] using hl)

/-- All centered moments vanish separately at every root of the border. -/
def Quiet (P Q : Plane K) (N i : ℕ) : Prop :=
  ∀ t ∈ (border P).roots.toFinset, ∀ p : ℕ,
    Value (center t P) (y K^p*center t Q) ((border P).rootMultiplicity t) N i 0

theorem Quiet.at_order (h : Quiet P Q N i) (hm : (border P).Monic)
    (hz : (border P).rootMultiplicity z = k) (hk : 0 < k) (p : ℕ) :
    Value (center z P) (y K^p*center z Q) k N i 0 := by
  rw [← hz]
  exact h z ((GD.root_mem hm.ne_zero).mpr (by omega)) p

variable [IsAlgClosed K]

theorem Quiet.global (h : Quiet P Q N i) (hm : 0 < m) (hi : i < N)
    (hb : (border P).Monic) (hd : (border P).natDegree = m)
    (hv : AtIndex P (vertical g*Q) m N i v) : v = 0 := by
  obtain ⟨B,R,hr,he⟩ := hv
  have hw : Probe P (vertical g*Q) (border P) m N i v :=
    ⟨_,_,hr,hr.border_of_degree (by omega) hb hd one_ne_zero (by simp),he⟩
  have ha : Readings P Q (border P) N i g.natDegree (fun _ _ => 0) :=
    fun t ht p _ => h t ht p
  rw [← ha.sum hm hi hw le_rfl]
  simp

/-- If every local contribution uses at most μ Taylor coefficients, the
first ∑ μ uncentered tests recover all the local contributions. -/
theorem isolate (hm : 0 < m) (hi : i < N) (hb : (border P).Monic)
    (hd : (border P).natDegree = m) {μ : K → ℕ}
    (hle : ∑ t ∈ (border P).roots.toFinset, μ t ≤ d)
    (hc : ∀ t ∈ (border P).roots.toFinset, ∀ q v, μ t ≤ q →
      Value (center t P) (y K^q*center t Q) ((border P).rootMultiplicity t) N i v → v = 0)
    (hw : ∀ p < d, AtIndex P (y K^p*Q) m N i 0) : Quiet P Q N i := by
  have hr (p : ℕ) : ∃ v, Probe P (y K^p*Q) (border P) m N i v := by
    obtain ⟨B,R,h,h'⟩ := prepared hb hd hm (by omega : 0 < N) (y K^p*Q)
    exact ⟨_,_,_,h,h',rfl⟩
  choose b hh using hr
  obtain ⟨a,ha⟩ := readings (d := d) (fun p _ => hh p) hm hi
  intro z hz p
  by_cases hp : p ≤ d
  · have h₁ : a z p = 0 := by
      refine no_reading hz hp hle (fun t ht q hq hl => hc t ht q _ hl (ha t ht q hq)) ?_
      intro g hg
      refine ha.sum hm hi (Probe.zero_poly (d := d) ?_ hg) hg.le
      intro q hq
      obtain ⟨B,R,ht,he⟩ := hw q hq
      exact ⟨_,_,ht,ht.border_of_degree (by omega) hb hd one_ne_zero (by simp),he⟩
    exact h₁ ▸ ha z hz p hp
  obtain ⟨u,hu⟩ := readings (d := p) (fun t _ => hh t) hm hi
  have hl := (Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) hz).trans hle
  have hv := hu z hz p le_rfl
  exact (hc z hz p _ (by omega) hv) ▸ hv

end J2.MomentOrder
