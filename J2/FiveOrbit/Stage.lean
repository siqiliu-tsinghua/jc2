module

public import J2.FiveOrbit.Input
public import J2.Cluster.Normalized
public import J2.OneNinetyTwo.Satellite
public import J2.GD.Positive.Orbit

/-! # The triple and five simple roots on the child chart -/

@[expose] public section
noncomputable section
namespace J2.FiveOrbit
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R U V T W G : Plane K} {J u v w p q z a b : K}
    {f g L : K[X]} {D c m n i j l N : ℕ}

abbrev inner (P : Plane K) := focus 7 5 (3*8) P
abbrev outer (Q : Plane K) := focus 7 5 (4*8) Q

structure Stage (P Q : Plane K) (f : K[X]) (J : K) : Prop where
  ne : f ≠ 0
  degree : f.natDegree = 8
  root : f.rootMultiplicity 0 = 3
  other : ∀ z, z ≠ 0 → f.rootMultiplicity z ≤ 1
  first : border P = f^3
  second : border Q = f^4
  jn : J ≠ 0
  equation : localJac 12 16 P Q = MvPolynomial.C J*x K^10

omit [IsAlgClosed K] in
theorem Input.stage (h : Input P Q H f L J a b) :
    ∃ g I, Stage (inner P) (outer Q) g I := by
  obtain ⟨m,hd,⟨α,_,hp⟩,β,_,hq⟩ := h.split.normalized h.tie
  obtain ⟨I,hi,hj⟩ := Cluster.source (h.toFace.at_zero h.root (by decide)) h.tie h.cut
  obtain ⟨F,hF,h₀⟩ := order_factor h.monic.ne_zero 0
  rw [h.root] at hF
  have ht (W : Plane K) (s : ℕ) (hw : border W = f^s) :
      (border W).coeff (s*8) = (F.eval 0)^s := by
    simpa [center,subst_id] using centered_top hw hF
  let l := GD.unitLeading (col H)
  have hs : C (F.eval 0)*GD.unitLeading l ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr h₀) (GD.unit_monic m.ne_zero).ne_zero
  have ho (z : K) : (C (F.eval 0)*GD.unitLeading l).rootMultiplicity z =
      l.rootMultiplicity z := by
    rw [rootMultiplicity_mul hs,rootMultiplicity_C,zero_add,GD.unit_order m.ne_zero]
  refine ⟨_,I,hs,by rw [natDegree_C_mul h₀,GD.unit_degree m.ne_zero,hd],
    (ho 0).trans h.orbit.order_zero,?_,
    border_from_top m.ne_zero hd hp ((h.tie.first.initial_top (by decide)).trans (ht P 3 h.first)),
    border_from_top m.ne_zero hd hq ((h.tie.second.initial_top (by decide)).trans (ht Q 4 h.second)),
    hi,hj⟩
  intro z hz
  rw [ho,h.orbit.order hz]
  exact (order_le_degree _ _).trans (by have := h.orbit.total; omega)

namespace Stage
variable (h : Stage P Q f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem chart (hz : f.rootMultiplicity z = n) (hn : 0 < n) :
    Chart (center z P) (center z Q) 3 4 4 18 n := by
  refine ⟨by decide,by decide,by decide,by decide,by omega,by decide,
    row_center_starts (h.first.trans_ne (pow_ne_zero _ h.ne)) ?_,
    row_center_starts (h.second.trans_ne (pow_ne_zero _ h.ne)) ?_,J,h.jn,?_⟩
  · rw [h.first,order_pow h.ne,hz]
  · rw [h.second,order_pow h.ne,hz]
  change localJac 12 16 (center z P) (center z Q) = MvPolynomial.C J*x K^10
  rw [center,localJac_subst_y,h.equation]
  simp [y]

theorem central : Tie P Q 3 4 3 1 2 ∧ ∃ u v, u ≠ 0 ∧ v ≠ 0 ∧
    EndForm 3 4 3 2 (initialCol P 1 2 9) (initialCol Q 1 2 12) u v := by
  obtain ⟨U,V,path,g,t⟩ := (h.chart h.root (by decide)).forced (a := 1) (b := 2)
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t (by decide)
  obtain ⟨G,hG,h₀⟩ := order_factor h.ne 0
  rw [h.root] at hG
  have hj : localJac 12 16 (center 0 P) (center 0 Q) = MvPolynomial.C J*x K^10 := by
    rw [center,localJac_subst_y,h.equation]; simp [y]
  have he := t.endForm g path h.first h.second hj hG (d := 5) rfl (by decide) rfl
  have hc : center (0:K) = AlgHom.id K (Plane K) := by ext i; fin_cases i <;> simp [center]
  rw [hc,AlgHom.id_apply,AlgHom.id_apply] at t he
  exact ⟨t,_,_,h₀,div_ne_zero (mul_ne_zero (by norm_num) h.jn) (by norm_num),he⟩

omit [CharZero K] in
theorem orders (hg : g ≠ 0) (hs : ∀ z, f.rootMultiplicity z = 1 → l ≤ g.rootMultiplicity z) :
    g.rootMultiplicity 0+5*l ≤ g.natDegree := by
  classical
  have h₀ : (0:K) ∈ f.roots.toFinset := (GD.root_mem h.ne).mpr (by rw [h.root]; decide)
  have hu (z : K) (hz : z ∈ f.roots.toFinset.erase 0) : f.rootMultiplicity z = 1 := by
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hz
    have := h.other z hne
    have := (GD.root_mem h.ne).mp hm
    omega
  have hc := GD.degree_sum f
  rw [← Finset.add_sum_erase _ _ h₀,h.root,h.degree,Finset.sum_congr rfl hu,
    Finset.sum_const,smul_eq_mul,mul_one] at hc
  have hw : (∑ z ∈ f.roots.toFinset, g.rootMultiplicity z) ≤ g.natDegree := by
    rw [← GD.degree_sum g]
    have he := Finset.sum_subset (Finset.subset_union_right (s₁ := f.roots.toFinset)
      (s₂ := g.roots.toFinset)) (f := fun z => g.rootMultiplicity z)
      (by intro z _ hn; rw [GD.root_mem hg] at hn; omega)
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; omega)
  rw [← Finset.add_sum_erase _ _ h₀] at hw
  apply le_trans _ hw
  apply Nat.add_le_add_left
  rw [show 5 = (f.roots.toFinset.erase 0).card by omega,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun z hz => hs z (hu z hz)

omit [CharZero K] in
theorem simple : ∃ z, f.rootMultiplicity z = 1 := by
  by_contra! he
  have hh := h.orders (g := 1) one_ne_zero (l := 1) (by intro z hz; exact absurd hz (he z))
  simp at hh

end Stage

end J2.FiveOrbit
