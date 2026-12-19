module

public import J2.ThreeEightyNine.SevenPoint
public import J2.Minors.Leading
public import J2.Minors.Reflect
public import J2.MomentOrder.Ceiling
public import J2.Residue.DoubleMoment

/-! # Exclusion by the third principal minor at the sevenfold point -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyNine.Seven
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R T U V W G : Plane K} {z w a b J v : K} {f : K[X]} {i j : ℕ} {M : ℕ → K[X]} {A : ℕ → Plane K}

open Minors

omit [CharZero K] [IsAlgClosed K] in
theorem third_initial {M : ℕ → K[X]}
    (hz : ∀ i j, j ≤ 4 → 3*i < 16+2*j → (M j).coeff i = 0)
    (ha : (M 1).coeff 6 ≠ 0) (hb : (M 4).coeff 8 ≠ 0) :
    X^20 ∣ (block M (Fin.val : Fin 3 → ℕ) Fin.val).det ∧
      (block M (Fin.val : Fin 3 → ℕ) Fin.val).det.coeff 20 ≠ 0 := by
  let w : Fin 3 → ℕ := fun i => i.val/2
  let A := Matrix.of fun r s : Fin 3 => (M (r.val+s.val)).coeff (6+w r+w s)
  have hw (r s : Fin 3) :
      At (6+w r+w s) (M (r.val+s.val)) (A r s) := by
    have hd : X^(6+w r+w s) ∣ M (r.val+s.val) := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      exact hz _ _ (by omega) (by unfold w at hi; omega)
    obtain ⟨D,he⟩ := hd
    refine ⟨D,he,?_⟩
    change D.eval 0 = (M (r.val+s.val)).coeff (6+w r+w s)
    rw [he]
    simpa only [zero_add,coeff_zero_eq_eval_zero] using (coeff_X_pow_mul D (6+w r+w s) 0).symm
  have h := At.det (A := block M (Fin.val : Fin 3 → ℕ) Fin.val)
    (G := A) (r := fun r => 6+w r) (s := w) hw
  rw [show (∑ r, (6+w r))+(∑ s, w s) = 20 by simp [w,Fin.sum_univ_succ]] at h
  refine ⟨?_,h.coeff.trans_ne ?_⟩
  · obtain ⟨g,hg,_⟩ := h
    exact ⟨g,hg⟩
  rw [Matrix.det_fin_three]
  norm_num [A,w,hz 7 3 (by decide) (by decide),hz 6 2 (by decide) (by decide),ha,hb]


namespace Point
variable (h : Point P Q R f J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem reverse :
    Moment.Ratio (invert 6 60 (P^2)) (invert 6 70 Q) 330 385 2 := by
  have ht := h.table.source h.source (by decide) (E' := 165) rfl (F' := 385) rfl
  have hp : invert 6 60 (P^2) = (invert 6 30 P)^2 := h.table.first.reindex_pow 1 2
  have ho : Moment.Order (invert 6 30 P) (invert 6 70 Q) 165 385 2 := by
    obtain ⟨u,hu⟩ := ht
    rw [Moment.Order,hu]
    exact dvd_mul_left _ _
  rw [hp]
  simpa only [pow_one,mul_one,one_mul] using (ho.power 1).denominator (by decide : 0 < 2)

theorem exclude : False := by
  obtain ⟨S,hs⟩ := table (h.table.monic.pow 2) (by decide) (by decide)
    (level_pow h.table.first 2) h.table.second
  have ht : Residue.Table (P^2) Q S 60 70 6 := hs
  choose T hT using MomentOrder.moment_table ht (by decide) (by decide)
  have read (i j : ℕ) : AtIndex (P^2) (y K^j*Q) 60 100 i ((forward T 60 j).coeff i) := by
    exact ⟨_,_,(hT j).forward _,by rw [forward,slice_coeff]⟩
  have hz (i j) (hj : j ≤ 4) (hi : 3*i < 16+2*j) : (forward T 60 j).coeff i = 0 :=
    h.early hj hi (read i j)
  have hb : (forward T 60 4).coeff 8 ≠ 0 := fun e => h.late (e ▸ read 8 4)
  have ha : (forward T 60 1).coeff 6 = 0 := by
    by_contra hn
    apply (third_initial hz hn hb).2
    exact Minors.ceiling ht hT (by decide) (k := 66) (by decide)
      h.reverse (by decide) (d := 2) (fun r => by omega) (fun s => by omega)
      (j := 214) (by simp [Fin.sum_univ_succ]) (by decide)
  have hp (d : ℕ) (hd : d ≤ 4) : MomentOrder.Prefix (P^2) Q 60 70 6 d := by
    induction d with
    | zero => intro p hp; omega
    | succ d ih =>
      have hh := ih (by omega)
      refine hh.succ (hT d) (fun i => ?_)
      by_contra hn
      have hi := MomentOrder.reverse_ceiling ht (by decide) h.reverse (E := 30)
        (F := 35) rfl rfl (by decide) hh (hT d) hn
      apply hn
      rw [forward,slice_coeff] at ha
      by_cases he : i = 6 ∧ d = 1
      · obtain ⟨rfl,rfl⟩ := he
        exact ha
      have he' := hz i d (by omega) (by omega)
      rwa [forward,slice_coeff] at he'
  have he := hT 4
  rw [forward,slice_coeff] at hb
  exact (by decide : ¬ 8*60+30*60 ≤ 35*60+(4+1)*30)
    (MomentOrder.reverse_ceiling ht (by decide) h.reverse (E := 30) (F := 35)
      rfl rfl (by decide) (hp 4 le_rfl) he hb)

end Point

end J2.ThreeEightyNine.Seven

open J2 in
theorem J2.ThreeEightyNine.track3 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {z : K}
    (g : Routed P Q H z 3 7 45 10 45 10 5 1 5 4 7 ⟨45,5,[]⟩) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := ThreeEightyNine.Seven.input g
  exact h.exclude
