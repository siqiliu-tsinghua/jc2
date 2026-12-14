module

public import J2.TwoForty.Triple.Site
public import J2.Cover.Cyclic
public import J2.Cover.Axis

/-! # Balancing the residues at the origin and the two opposite roots -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q W : Plane K} {a J : K} {f : Polynomial K}
    {d i n : ℕ}

open MvPolynomial in
theorem character (h : Congruent P 2 n) : Cover.Character 1 2 n P := by
  intro t ht
  have hn : t ≠ 0 := by rintro rfl; simp at ht
  ext w
  rw [← idx_eta w]
  change entry _ _ _ = entry _ _ _
  rw [entry_dilate,pow_one,← pow_add]
  by_cases he : entry P (w 0) (w 1) = 0
  · rw [he,mul_zero]
  rw [entry,idx_eta] at he
  rw [Cover.unity ht (h _ (mem_support_iff.mpr he)),inv_mul_cancel₀ (pow_ne_zero n hn),one_mul]

theorem balanced [CharZero K] {m : ℕ} (ha₀ : a ≠ 0) (hm₀ : 0 < m)
    (ht : MonicY P (m+(m+m))) (h₁ : Bound ordinary P (↑(m+(m+m):ℕ)))
    (hp : border P = base a^m) (hg₀ : Congruent P 2 m)
    (hb : Bound ordinary W (↑d:ℤ)) (hc : Congruent W 2 n)
    (hd : d < i+(m+(m+m)-1)) (hi : i < 512) (he : m+i ≡ n+1 [MOD 2]) :
    ∃ v w : K, Value P W m 512 i v ∧ Value (center a P) (center a W) m 512 i w ∧
      v+w+w = 0 := by
  obtain ⟨R,t⟩ := table ht (by omega) (by decide : 0 < 1) (Cover.diag h₁)
    (Cover.diag hb)
  have hz : entry R i (m+(m+m)-1) = 0 := by
    by_contra hn
    have := t.numerator _ (MvPolynomial.mem_support_iff.mpr hn)
    rw [wt_dir,idx_left,idx_right] at this
    omega
  let g := (X-C a)*(X-C (-a))
  have hm : g.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
  have hg : g.natDegree = 2 := by
    rw [show g = _ from rfl,(monic_X_sub_C a).natDegree_mul (monic_X_sub_C _)]
    simp
  have hb₀ : border P = (X-C 0)^m*g^m := by
    rw [hp,base,map_zero,sub_zero,mul_assoc,mul_pow]
  have h₀ := coprime_linear (z := (0:K)) (v := g) (by simp [g,ha₀])
  obtain ⟨B,D,S,T,hB,hD,hu,hv,hs⟩ := (t.forward 512).split
    hm₀ (by omega : 0 < (m+m)) ((monic_X_sub_C _).pow _) (by simp)
    (hm.pow m) (by rw [natDegree_pow,hg];omega) hb₀ h₀.pow hi
  have h₁ := coprime_linear (z := a) (v := X-C (-a)) (by simp [ha₀])
  rw [show g = _ from rfl,mul_pow] at hv
  obtain ⟨A,L,U,V,hA,hL,ha,hl,ht⟩ := hD.split
    hm₀ hm₀ ((monic_X_sub_C _).pow _) (by simp)
    ((monic_X_sub_C _).pow _) (by simp) hv h₁.pow hi
  have hx := hA.centered hm₀ ha i
  have hy := hL.centered hm₀ hl i
  have heq := Cover.agree (character hg₀) (character hc) (by decide)
    (a := 1) (by decide) he hm₀ hi ha₀ (neg_sq a) hx hy
  refine ⟨entry S i (m-1),_,?_,hx,?_⟩
  · simpa [center,subst_id] using hB.centered hm₀ hu i
  rw [show entry R i (m+(m+m)-1) = 0 from hz,show entry T i ((m+m)-1) = _ from ht,← heq,
    ← add_assoc] at hs
  exact hs.symm

namespace Frame
variable (h : Frame P Q a J f)
include h

theorem monicY : MonicY P 36 :=
  Cover.monic h.first ((base_monic a).pow 12) (by rw [natDegree_pow,base_degree]) h.left.first

theorem balance [CharZero K] (hb : Bound ordinary W (↑d:ℤ)) (hc : Congruent W 2 n)
    (hd : d < i+35) (hi : i < 512) (he : 12+i ≡ n+1 [MOD 2]) :
    ∃ v w : K, Value P W 12 512 i v ∧ Value (center a P) (center a W) 12 512 i w ∧
      v+w+w = 0 :=
  balanced h.nz (by decide) h.monicY h.first h.left.first h.left.parity hb hc hd hi he

theorem equation_at (z : K) :
    localJac 36 48 (center z P) (center z Q) = MvPolynomial.C J*x K^77 := by
  rw [center,localJac_subst_y,h.equation]
  simp [y]

theorem away [CharZero K] : Chart (center a P) (center a Q) 3 4 12 7 4 := by
  classical
  have hs : (base a).rootMultiplicity a = 1 := by
    rw [base,rootMultiplicity_mul (base_monic a).ne_zero,
      rootMultiplicity_eq_zero (p := X-C (-a)) (by simp [IsRoot,h.nz]),
      add_zero,rootMultiplicity_mul (monic_X.mul (monic_X_sub_C a)).ne_zero,
      rootMultiplicity_eq_zero (p := X) (by simp [IsRoot,h.nz]),zero_add,rootMultiplicity_X_sub_C,
      ite_eq_left rfl]
  have hn := mt (comp_X_add_C_eq_zero_iff (t := a)).mp (pow_ne_zero 4 (base_monic a).ne_zero)
  have ho : ((base a^4).comp (X+C a)).rootMultiplicity 0 = 4 := by
    rw [order_comp (pow_ne_zero 4 (base_monic a).ne_zero) (by simp),eval_add,eval_X,eval_C,zero_add,
      order_pow (base_monic a).ne_zero,hs,mul_one]
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    Double.Column.starts ?_ hn ho,Double.Column.starts ?_ hn ho,J,h.jn,h.equation_at a⟩
  · rw [border_center,h.left.first,← pow_comp,← pow_mul]
  · rw [border_center,h.right.first,← pow_comp,← pow_mul]

theorem surviving [CharZero K] [IsAlgClosed K] : Survives (center a P) (center a Q) := by
  obtain ⟨v,w,hv,hw,he⟩ := h.balance (d := 48) h.second h.right.parity (i := 15)
    (by decide) (by decide) (by decide)
  obtain ⟨_,_,g⟩ := h.origin
  apply survives h.away hw
  rintro rfl
  exact g.nonzero hv (by simpa using he)

open Cluster Opposite in
/-- At either nonzero root, the only alternative to a triple point is
the split into four simple points with denominator three. -/
theorem alternatives [CharZero K] [IsAlgClosed K] :
    TripleAt (center a P) (center a Q) J ∨
    ∃ U V H : Plane K, Shifts 3 4 7 4 (center a P) (center a Q) U V ∧
      Chart U V 3 4 12 7 4 ∧ Tie U V 3 4 4 8 3 ∧ Cut 3 4 12 7 4 8 3 4 13 ∧
      Split U V H 3 4 4 8 3 ∧ (col H).rootMultiplicity 0 = 1 ∧
      ∃ L, Orbits (GD.unitLeading (col H)) L 3 ((col H).rootMultiplicity 0) ∧ masses L = [1] := by
  obtain ⟨U,V,H,path,g,⟨t,_,s,z,hz⟩|w⟩ := h.surviving
  · left
    apply TripleAt.back path
    obtain ⟨hm,hd,⟨p,_,hp⟩,q,_,hq⟩ := s.normalized t
    let L := X*(X-C (-a))
    have hf : base a = (X-C a)^1*L := by rw [base,pow_one,mul_comm X,mul_assoc]
    have hn : L.eval a ≠ 0 := by simp [L,h.nz]
    refine make_site t.first t.second h.jn (path.keep (h.equation_at a))
      (pow_ne_zero 4 hn) ?_ ?_ hm hd ((GD.unit_order (s.col_ne t.bp) z).trans hz) hp hq
    · rw [path.border_eq.1,← pow_mul]
      exact centered_top h.left.first hf
    · rw [path.border_eq.2,← pow_mul]
      exact centered_top h.right.first hf
  exact .inr ⟨U,V,H,path,g,w⟩

end Frame

end J2.TwoForty.First
