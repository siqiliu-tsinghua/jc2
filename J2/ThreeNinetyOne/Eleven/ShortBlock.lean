module

public import J2.ThreeNinetyOne.Eleven.ShortCong

/-! # The seven-term bands in the inner root modulo seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

def band (β : K) (j : ℕ) := if j = 0 then 1 else if j = 1 then 2*β else if j = 2 then β^2 else 0

theorem band_mem (hb : β ∈ O) (j : ℕ) : band β j ∈ O := by
  dsimp [band]
  split_ifs
  · exact O.one_mem
  · exact mul_mem (Red.ofNat O 2).mem hb
  · exact pow_mem hb 2
  exact O.zero_mem

theorem band_drift (hb : β ∈ O) (hj : j+1 < 7) :
    ∃ x ∈ O, 4*(j+1:K)*band β (j+1)+β*(4*(j:K)-1)*band β j = 7*x := by
  have hh : j ≤ 5 := by omega
  interval_cases j
  · exact ⟨β,hb,by norm_num [band]; ring⟩
  · exact ⟨2*β^2,mul_mem (Red.ofNat O 2).mem (pow_mem hb _),by norm_num [band]; ring⟩
  · exact ⟨β^3,pow_mem hb 3,by norm_num [band]; ring⟩
  all_goals exact ⟨0,O.zero_mem,by norm_num [band]⟩

variable [CharZero K] [CharP (ResidueField O) 7]

theorem band_next (hb : Red O β 1) (hj : j+1 < 7)
    (hc : c ∈ O) (ha : Cong7 O a (c*band β j))
    (hh : (7:K)⁻¹*(4*(↑(7*k+j)+1:K)*b+β*(4*↑(7*k+j)-1:K)*a) ∈ O) :
    Cong7 O b (c*band β (j+1)) := by
  let i := 7*k+j
  have hn : (4:ResidueField O)*(↑i+1) ≠ 0 := by
    apply mul_ne_zero (char_ne 4 (by decide))
    rw [← Nat.cast_succ]
    apply char_ne
    dsimp [i]
    omega
  have hu := (Red.ofNat O 4).mul ((Red.nat O i).add (Red.one O))
  apply Cong7.cancel hu hn (mul_mem hc (band_mem hb.mem _))
  have hm : c * band β j ∈ O := ha.mem
  obtain ⟨x,hx,he⟩ := ha.err
  obtain ⟨y,hy,hf⟩ := band_drift hb.mem hj
  refine ⟨mul_mem hu.mem (mul_mem hc (band_mem hb.mem _)),_,
    sub_mem (sub_mem (sub_mem hh (mul_mem hc hy))
      (mul_mem (mul_mem hb.mem (sub_mem (mul_mem (Red.ofNat O 4).mem (Red.nat O i).mem) O.one_mem)) hx))
      (mul_mem (mul_mem (Red.ofNat O 4).mem (Red.nat O k).mem)
        (add_mem (mul_mem hc (band_mem hb.mem (j+1))) (mul_mem hb.mem hm))),?_⟩
  dsimp [i]
  rw [he]
  push_cast
  field_simp
  linear_combination -c*hf

/-- Through the available order each successive band has shape
`(1,2β,β²,0,0,0,0)` times its leading coefficient, modulo (7). -/
structure Bands (O : ValuationSubring K) (w : K[X]) (β : K) : Prop where
  root : Red O β 1
  coeff : ∀ k j, j < 7 → 7*k+j < 55 →
    Cong7 O (w.coeff (7*k+j)) (w.coeff (7*k)*band β j)

theorem bands (hw : RedPoly O w W) (hu : w.coeff 0 = 1)
    (hb : Red O β 1) (hp : RedPoly O (C (7:K)⁻¹*derivative N) P)
    (he : Agree 55 (w^4) (L β*N)) : Bands O w β := by
  refine ⟨hb,?_⟩
  intro k j hj hi
  induction j with
  | zero => simpa [band] using Cong7.refl (hw.coeff (7*k)).mem
  | succ j ih =>
    exact band_next (k:=k) hb hj (hw.coeff _).mem (ih (by omega) (by omega))
      (drift_small hw hu hb hp he hi)

theorem Profile.bands [IsAlgClosed K] (pr : Profile O f g h r t l w v z c e W) :
    ∃ β, Bands O (Good.dilate v⁻¹ w) β := by
  obtain ⟨β,N,hb,he,hN,hd⟩ := pr.factor
  obtain ⟨P,hp⟩ := pr.derivative he hN hd
  have hw := pr.stage.roots
  refine ⟨β,Short.bands hw.large (by simp [coeff_dilate,hw.w0]) hb hp ?_⟩
  simpa only [he,map_pow] using agree_dilate hw.right v⁻¹

end Short

end J2.ThreeNinetyOne.Eleven
