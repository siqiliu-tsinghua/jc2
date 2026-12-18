module

public import J2.Seven348.Common.Live
public import J2.Seven348.Common.Secondary

/-! # A second face and its observed minors -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Common
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V W Z : Plane K} {f : K[X]} {z r J : K}
    {m k l n a b d i j E F N p q : ℕ} {I H : Fin n → ℕ} {M : ℕ → K[X]} {c : ℤ} {w : Weight}
open Minors

theorem observe (h : Pair P Q R f J) (hm : Mass f n)
    (hp : Level (dir p 1) P 48)
    (hb : (p = 1 ∧ a = 4 ∧ k = 40) ∨ (p = 2 ∧ a = 9 ∧ k = 32)) :
    let U := reindex (dir p 1) 48 1 P
    let V := zoom a p (invert 5 72 Q)
    ∃ c : ℤ, c ≤ 0 ∧ Moment.Ratio U V k (p*348) c ∧
      ∃ M, Minors.Table U V U 48 20000 2 M ∧
      (principalDet M n).coeff (n*(p*348-k)+n*n) ≠ 0 := by
  intro U V
  have hs : Source (invert 5 48 P) (invert 5 72 Q) 232 348 2 :=
    h.table.source h.source (by decide) (by decide) (by decide)
  have he : a+1 = p*5 := by omega
  obtain ⟨hw,hv⟩ := Residue.tilt h.table.first hp (a := 1) he
  have hs' := hs.change (by decide) (by omega) hw
  rw [hv,show p*232-a*48 = k by omega] at hs'
  choose T ht using MomentOrder.moment_table h.table (by decide) (by decide)
  have hx := hm.live h ht
  have hn := hm.size
  have hi (j : Fin n) : j.val ≤ 2 := by omega
  have ha : (∑ i : Fin n, i.val)+(∑ i : Fin n, i.val) = n*(n-1) := by
    rcases hn with rfl|rfl
    · exact principal_indices 1
    exact principal_indices 2
  obtain ⟨i,M,t,hl,hu⟩ := Minors.outside h.table ht (k := 125) (by decide)
    hp he (by omega) hi hi (i := 4*n) (j := 121*n+n*(n-1)*5)
    (by rw [ha]; omega) hx 20000
  rw [ha] at hl
  have hl' : i = n*(p*348-k)+n*n := by
    rcases hn with rfl|rfl <;> rcases hb with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      norm_num at hl ⊢ <;> omega
  rw [hl'] at hu
  exact ⟨(p:ℤ)*2-a,by omega,MomentOrder.ratio_of_source hs',_,t,hu⟩

omit [CharZero K] [IsAlgClosed K] in
theorem second_face (h : Bound (dir p 1) P 48)
    (ht : Bound (dir (p+1) 1) P 56)
    (hb : (p = 1 ∧ k = 40 ∧ b = 2) ∨ (p = 2 ∧ k = 32 ∧ b = 3)) :
    let U := reindex (dir p 1) 48 1 P
    Bound (inward 1 b) U (-k) ∧
    faceCol (inward 1 b) (-k) U = faceCol (dir (p+1) 1) 56 P := by
  intro U
  have hw (d : Exponent) (hd : d ∈ P.support) :
      wt (inward 1 b) (idx (48-wt (dir p 1) d).toNat (d 1)) =
      p*(wt (dir (p+1) 1) d-56)-k := by
    rw [wt_inward,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr (h d hd)),wt_dir,wt_dir]
    rcases hb with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num <;> ring
  constructor
  · intro d hd
    obtain ⟨t,hh,rfl⟩ := reindex_hit hd
    rw [hw t hh]
    have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg p) (sub_nonpos.mpr (ht t hh))
    omega
  have hn : (p:ℤ) ≠ 0 := by omega
  unfold U
  rw [faceCol,faceCol,P.as_sum,map_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have eq : (p:ℤ)*(wt (dir (p+1) 1) d-56)-k = -k ↔ wt (dir (p+1) 1) d = 56 := by
    rw [sub_eq_neg_self,mul_eq_zero,or_iff_right hn,sub_eq_zero]
  simp only [reindex_monomial,face_monomial,hw _ hd,eq]
  split
  · simp [monomial_pair]
  rfl

end J2.Seven348.Common
