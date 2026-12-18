module

public import J2.Seven360.Angular

/-! # The proper part reads a weighted local angular coefficient -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

open Minors Hankel
variable {g : K[X]}

theorem Grid.reading (c : Grid P Q Z s) (h : Sites b P Q f J s M)
    (hs : 7*s.card = k+1) (hn : 2*b+52 ≤ n) (hi : i < 8)
    (t : Read P (vertical A*Q) T (2*b) n g) :
    ∃ G L : K[X], G.natDegree ≤ k ∧ G.coeff k = g.coeff i ∧
      G = A*coeffX Z i-nodes s^7*L := by
  obtain ⟨R,q,rfl⟩ := t
  exact c.proper h A hs hn hi ⟨T,R,q,(slice_coeff ..).symm⟩

theorem Grid.zero (c : Grid P Q Z s) (h : Sites b P Q f J s M)
    (hs : 7*s.card = k+1) (hn : 2*b+52 ≤ n)
    (t : Read P (vertical A*Q) T (2*b) n g)
    (hl : l ≤ 7) (ha : nodes s^l ∣ A) (hi : i < 8+l) : (expand K 2 g).coeff i = 0 := by
  rw [coeff_expand (by decide : 0 < 2)]
  split
  · rename_i he
    obtain ⟨G,L,hg,hg',eq⟩ := c.reading h hs hn (i := i/2) (by omega) t
    have hd : nodes s^7 ∣ G := by
      rw [eq]
      apply dvd_sub _ (dvd_mul_right ..)
      have hb := mul_dvd_mul ha (c.dvd h (k := 7-l) (i := i/2) (by omega))
      rwa [← pow_add,Nat.add_sub_of_le hl] at hb
    by_cases he : G = 0
    · rw [← hg',he,coeff_zero]
    have hh := natDegree_le_of_dvd hd he
    rw [natDegree_pow,nodes_degree] at hh
    omega
  rfl

omit [CharZero K] [IsAlgClosed K] in
theorem proper_value {G L : K[X]} (hz : z ∈ s) (hs : 7*s.card = k+1) (hg : G.natDegree ≤ k)
    (he : G = nodes s^6*nodes (s.erase z)*A-nodes s^7*L) :
    G.coeff k = A.eval z := by
  let F := nodes s^6*nodes (s.erase z)
  have hf : F.Monic := ((nodes_monic _).pow _).mul (nodes_monic _)
  have hd : F.natDegree = k := by
    rw [show F = _ from rfl,natDegree_mul ((nodes_monic _).pow _).ne_zero
      (nodes_monic _).ne_zero,natDegree_pow,nodes_degree,nodes_degree,Finset.card_erase_of_mem hz]
    omega
  let D := A-(X-C z)*L
  have hD : G = F*D := by
    unfold F D
    rw [he,nodes_split hz]
    ring
  have hd' : D.natDegree = 0 := by
    by_cases hu : D = 0
    · simp [hu]
    rw [hD,natDegree_mul hf.ne_zero hu,hd] at hg
    omega
  have hev : D.coeff 0 = A.eval z := by
    calc
      _ = D.eval z := by rw [eq_C_of_natDegree_eq_zero hd',eval_C,coeff_C_zero]
      _ = _ := by simp [D]
  rw [hD,eq_C_of_natDegree_eq_zero hd',hev,coeff_mul_C,← hd,coeff_natDegree,hf.leadingCoeff,one_mul]

theorem Grid.edge (c : Grid P Q Z s) (h : Sites b P Q f J s M)
    (hs : 7*s.card = k+1) (hn : 2*b+52 ≤ n) (hz : z ∈ s)
    (t : Read P (vertical A*Q) T (2*b) n g)
    (hl : l ≤ 6) (ha : A = nodes s^l*nodes (s.erase z)^(8-l)) :
    At (8+l) (expand K 2 g) (ray Z z ((derivative (nodes s)).eval z) l) := by
  have hv : X^(8+l) ∣ expand K 2 g :=
    X_pow_dvd_iff.mpr fun i hi => c.zero h hs hn t (by omega : l ≤ 7)
      (by rw [ha]; exact dvd_mul_right ..) hi
  suffices he : (expand K 2 g).coeff (8+l) = ray Z z ((derivative (nodes s)).eval z) l by
    obtain ⟨W,hw⟩ := hv
    refine ⟨W,hw,?_⟩
    rw [hw,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero] at he
    exact he
  rw [coeff_expand (by decide : 0 < 2),ray]
  by_cases hm : 2 ∣ l
  · rw [ite_eq_left (by omega),ite_eq_left hm,show (8+l)/2 = 4+l/2 by omega]
    obtain ⟨G,L,hg,hg',eq⟩ := c.reading h hs hn (i := 4+l/2) (by omega) t
    obtain ⟨D,hD⟩ := c.dvd h (k := 6-l) (i := 4+l/2) (by omega)
    have he : G = nodes s^6*nodes (s.erase z)*(nodes (s.erase z)^(6-l+1)*D)-nodes s^7*L := by
      rw [eq,ha,hD,mul_mul_mul_comm _ _ (nodes s^(6-l)) D,← pow_add,Nat.add_sub_of_le hl,
        show 8-l = 6-l+1+1 by omega,pow_succ' (nodes (s.erase z))]
      ring
    rw [← hg',proper_value hz hs hg he,Seven348.Cleared.lead hz hD,nodes_derivative hz,
      eval_mul,eval_pow,pow_succ',mul_assoc]
  rw [ite_eq_right (by omega),ite_eq_right hm]

end J2.Seven360
