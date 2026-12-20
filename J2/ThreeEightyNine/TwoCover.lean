module

public import J2.ThreeEightyNine.TwoSmall
public import J2.Approx.Row

/-! # A quadratic that covers every central point -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Eights
open Polynomial Poles Residue Minors Hankel

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {J : K} {f : K[X]} {T : ℕ → Plane K} {A z u v : K} {G : Plane K} {i j k : ℕ} {n : ℕ} {b c : K}

/-- The required order of vanishing at each point of the central face. -/
def Covers (P : Plane K) (M : K[X]) : Prop :=
  ∀ z : K, (X-C z)^((border (central P)).rootMultiplicity z / 12) ∣ M

theorem Twin.cover (g : Twin P Q R T f J A 3) :
    ∃ M : K[X], M.Monic ∧ M.natDegree = 2 ∧ Covers P M := by
  classical
  let H := border (central P)
  have hd : H.natDegree = 30 := g.central_degree
  have hn : H ≠ 0 := by intro h; rw [h,natDegree_zero] at hd; omega
  let L := ∏ z ∈ H.roots.toFinset, (X-C z)^(H.rootMultiplicity z/12)
  have hm : L.Monic := monic_prod_of_monic _ _ fun z _ => (monic_X_sub_C z).pow _
  have he := (IsAlgClosed.splits H).eq_prod_roots
  rw [Finset.prod_multiset_map_count] at he
  simp only [count_roots] at he
  have hf : L^12 ∣ H := by
    rw [he]
    refine dvd_mul_of_dvd_right ?_ _
    refine ⟨∏ z ∈ H.roots.toFinset, (X-C z)^(H.rootMultiplicity z%12),?_⟩
    unfold L
    rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun z _ => ?_
    rw [← pow_mul,← pow_add,show H.rootMultiplicity z/12*12+H.rootMultiplicity z%12 =
      H.rootMultiplicity z by omega]
  have hl := natDegree_le_of_dvd hf hn
  rw [natDegree_pow,hd] at hl
  refine ⟨L*X^(2-L.natDegree),hm.mul (monic_X_pow _),?_,?_⟩
  · rw [hm.natDegree_mul (monic_X_pow _),natDegree_X_pow]
    omega
  intro z
  change (X-C z)^(H.rootMultiplicity z/12) ∣ _
  by_cases hz : z ∈ H.roots.toFinset
  · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun t => (X-C t)^(H.rootMultiplicity t/12)) hz) _
  rw [Multiset.mem_toFinset,← Multiset.count_pos,count_roots] at hz
  rw [show H.rootMultiplicity z = 0 by omega,Nat.zero_div,pow_zero]
  exact one_dvd _

def Covered (M : K[X]) (d : ℕ) (G : Plane K) : Prop :=
  ∃ U V : Plane K, zoom 1 1 G = x K^d*(vertical M*U + x K^2*V)

omit [CharZero K] [IsAlgClosed K] in
theorem cover_order {M : K[X]} {U V : Plane K} (h : (X-C z)^(k/12) ∣ M)
    (hl : i*k ≤ j*24) :
    x K^(i*(k/12)) ∣ zoom i j (center z (vertical M*U + x K^2*V)) := by
  obtain ⟨N,rfl⟩ := h
  have he : i*(k/12) ≤ j*2 := by
    have hh := Nat.mul_le_mul_left i (show k/12*12 ≤ k by omega)
    rw [← Nat.mul_assoc] at hh
    omega
  simp only [map_add,map_mul,map_pow,map_sub,vertical_X,vertical_C]
  apply dvd_add
  · apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    simp only [center,subst_y,subst_C,zoom]
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by simp) _
  · apply dvd_mul_of_dvd_left
    simp only [center,subst_x,zoom,← pow_mul]
    exact pow_dvd_pow _ he

end J2.ThreeEightyNine.Eights
