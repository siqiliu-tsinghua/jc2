module

public import J2.Poles.GroupMoments
public import J2.Residue.Linear
public import J2.Residue.RationalWeight

/-! # Local residue functionals on polynomial weights -/

@[expose] public section
noncomputable section
namespace J2.FivePair
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q R S G B W : Plane K} {f : Polynomial K}
    {a b c d e u v t z J : K} {i j k l r s m n E F N : ℕ}

variable {L M : Plane K → K}

def Functional (P Q : Plane K) (m N i : ℕ) (L : Plane K → K) : Prop :=
  ∀ G, Value P (G*Q) m N i (L G)

namespace Functional

theorem exists_at [IsAlgClosed K] (hb : border P = f^r) (hf : f.Monic)
    (hd : f.natDegree = m) (hr : 0 < r) (hm : 0 < m) (hi : i < N)
    (hz : f.rootMultiplicity z = k) (hk : 0 < k) (Q : Plane K) :
    ∃ L, Functional (center z P) (center z Q) (r*k) N i L := by
  have hv (G : Plane K) : ∃ w, Value (center z P) (G*center z Q) (r*k) N i w := by
    obtain ⟨T,R,ht,_⟩ := prepared (by rw [hb]; exact hf.pow r)
      (by rw [hb,natDegree_pow,hd]) (Nat.mul_pos hr hm) (show 0 < N by omega)
      (center (-z) G*Q)
    have hu : AtIndex P (center (-z) G*Q) (r*m) N i (entry R i (r*m-1)) := ⟨_,_,ht,rfl⟩
    obtain ⟨w,_,hw⟩ := hu.root_sum (c := 1) (by rw [map_one,one_mul,hb])
      one_ne_zero hf hd hr hm hi
    have ha := hw z ((rootMultiplicity_pos hf.ne_zero).mp (by omega))
    have hc : center z (center (-z) G) = G := by simp [center,subst_subst]
    rw [hz,map_mul,hc] at ha
    exact ⟨_,ha⟩
  exact ⟨fun G => (hv G).choose,fun G => (hv G).choose_spec⟩

theorem add (h : Functional P Q m N i L) (hi : i < N) (U V : Plane K) :
    L (U+V) = L U + L V := by
  have hu := h (U+V)
  rw [add_mul] at hu
  exact hu.unique ((h U).add (h V)) hi

theorem scale (h : Functional P Q m N i L) (hi : i < N) (c : K) (U : Plane K) :
    L (MvPolynomial.C c*U) = c*L U := by
  have hu := h (MvPolynomial.C c*U)
  rw [mul_assoc] at hu
  apply hu.unique _ hi
  simpa using (h U).pad c 0

theorem sub (h : Functional P Q m N i L) (hi : i < N) (U V : Plane K) :
    L (U-V) = L U - L V := by
  rw [show U-V = U+MvPolynomial.C (-1:K)*V by simp [sub_eq_add_neg],h.add hi,h.scale hi]
  ring

theorem step (h : Functional P Q m N (i+1) L) (g : Functional P Q m N i M)
    (hi : i+1 < N) (U : Plane K) : L (x K*U) = M U := by
  have hu := h (x K*U)
  rw [mul_assoc] at hu
  apply hu.unique _ hi
  simpa using (g U).pad 1 1

end Functional

theorem Functional.on_border {L : Plane K → K} (h : Functional P Q m N i L)
    (hi : i < N) (hx : ∀ U, L (x K*U) = 0) (he : border G = border W) : L G = L W := by
  obtain ⟨U,hu⟩ := x_dvd (P := G-W) (by rw [map_sub,he,sub_self])
  apply sub_eq_zero.mp
  rw [← h.sub hi,hu,hx]

open scoped Classical in
theorem pair_sum [CharZero K] [IsAlgClosed K] {L M : Plane K → K} {δ : ℤ}
    (hb : border P = f^r) (hf : f.Monic) (hd : f.natDegree = m)
    (hr : 0 < r) (hm : 0 < m) (hi : i+2*E < N)
    (ht : t ≠ 0) (h₀ : f.rootMultiplicity 0 = k) (h₁ : f.rootMultiplicity t = k)
    (hk : 0 < k) (hs : ∀ b : K, b ≠ 0 → b ≠ t → f.rootMultiplicity b ≤ 1)
    (hj : RationalSource P (G*Q) E F δ) (hc : δ*r ≤ E) (he : ((E:ℤ)+i-F)*r < E)
    (hL : Functional (center 0 P) (center 0 Q) (r*k) N i L)
    (hM : Functional (center t P) (center t Q) (r*k) N i M)
    (h : AtIndex P (G*Q) (r*m) N i 0) : L (center 0 G) + M (center t G) = 0 := by
  have hn : i < N := by omega
  obtain ⟨w,hw,hv⟩ := h.root_sum (c := 1) (by rw [map_one,one_mul,hb])
    one_ne_zero hf hd hr hm hn
  have hu (z : K) (hz : f.rootMultiplicity z = k) :
      Value (center z P) (center z G*center z Q) (r*k) N i (w z) := by
    rw [← map_mul,← hz]
    exact hv _ ((rootMultiplicity_pos hf.ne_zero).mp (by omega))
  rw [(hL _).unique (hu _ h₀) hn,(hM _).unique (hu _ h₁) hn]
  refine Eq.trans ?_ hw
  have hsub : ({0,t} : Finset K) ⊆ f.roots.toFinset := by
    intro z hz
    rw [GD.root_mem hf.ne_zero]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> omega
  rw [← Finset.sum_subset hsub,Finset.sum_pair ht.symm]
  intro z hz hz'
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz'
  have ho := (GD.root_mem hf.ne_zero).mp hz
  have h₁' := hs z hz'.1 hz'.2
  have ha := hv z ((rootMultiplicity_pos hf.ne_zero).mp ho)
  rw [show f.rootMultiplicity z = 1 by omega,mul_one] at ha
  obtain ⟨B,S,g,hb',hw'⟩ := ha
  by_contra hh
  exact he.not_ge (g.rational_weight hr hb' hi (by rwa [hw']) (hj.centered z) hc)

end J2.FivePair
