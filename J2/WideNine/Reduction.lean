module

public import J2.WideNine.Exchange

/-! # Reducing the two original paths to the same quadratic on the reverse side -/

@[expose] public section
noncomputable section
namespace J2.WideNine
open Polynomial Residue Poles
open TwoFiftyFive.Nine (OrbitData)

variable {K : Type*} [Field K] {P Q R T U V W A B : Plane K}
    {f g D : Polynomial K} {a b α β z J : K} {m n e i j : ℕ}
open TwoTen.Ten (cross)
open TwoHundred.Seven (light reverse)
open Cluster (focus)

def Depth (P : Plane K) (e : ℕ) (D : K[X]) :=
  ∀ z : K, 0 < D.rootMultiplicity z →
    Bound (inward 1 (D.rootMultiplicity z)) (center z (reverse (30*e) P))
      (-↑(15*e*D.rootMultiplicity z:ℕ))

/-- The inner column has a single light place at the origin. -/
structure SplitPair (P Q : Plane K) (α β a J : K) (f : K[X]) : Prop extends
    OrbitData (MvPolynomial.C α*focus 1 2 50 P) (MvPolynomial.C β*focus 1 2 75 Q) f a J where
  origin : f.rootMultiplicity 0 = 1
  firstBound : Bound (inward 1 2) P (-50)
  secondBound : Bound (inward 1 2) Q (-75)

variable [CharZero K] [IsAlgClosed K]

omit [CharZero K] in
theorem Depth.frame (h : Depth P e D) (hm : D.Monic)
    (hh : Bound (dir 1 1) P (↑(30*e:ℕ))) (hi : Bound (inward 1 2) P (-↑(25*e:ℕ)))
    (hf : Bound (inward 1 1) (MvPolynomial.C α*focus 1 2 (25*e) P) (-↑e)) :
    Frame e (MvPolynomial.C α*P) (MvPolynomial.C α*focus 1 2 (25*e) P) D := by
  refine ⟨hh.C_mul _,hi.C_mul _,by rw [focus,focus,reindex_C_mul],hf,?_⟩
  intro i
  have hh' : Depth (MvPolynomial.C α*P) e D := by
    intro z hz
    rw [TwoHundred.Seven.reverse,reindex_C_mul,map_mul,center,subst_C]
    exact (h z hz).C_mul _
  have hv := row_divisibility (E:=15*e) (P:=reverse (30*e) (MvPolynomial.C α*P)) hm.ne_zero
    (by decide : 0 < 1) (fun z hz => by rw [Nat.cast_one,one_mul]; exact hh' z hz) i
  rwa [one_mul] at hv

theorem close (h : SplitPair P Q α β a J f) (hp : Bound (dir 1 1) P 60)
    (hq : Bound (dir 1 1) Q 90) (hm : D.Monic) (hd : D.natDegree = 2)
    (hP : Depth P 2 D) (hQ : Depth Q 3 D) : False := by
  have g := h.toOrbitData
  have c := g.chart g.plus (by decide)
  obtain ⟨_,_,path,_,t⟩ := c.forced (a := 1) (b := 2) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := path.trivial c (by decide)
  let U := MvPolynomial.C α*focus 1 2 50 P
  let V := MvPolynomial.C β*focus 1 2 75 Q
  have h₁ : Starts U 2 := by
    refine ⟨?_,?_⟩
    · rw [g.first]; exact pow_ne_zero _ g.monic.ne_zero
    rw [← row_order_zero,g.first,order_pow g.monic.ne_zero,h.origin]
  have h₂ : Starts V 3 := by
    refine ⟨?_,?_⟩
    · rw [g.second]; exact pow_ne_zero _ g.monic.ne_zero
    rw [← row_order_zero,g.second,order_pow g.monic.ne_zero,h.origin]
  have hf : Bound (inward 1 1) U (-2) := GD.light_ordinary h₁ (by decide)
    (c:=3) (by decide) (E:=10) (F:=15) (by decide) g.equation g.jn
  have hj : localJac 15 10 V U = MvPolynomial.C (-J)*x K^22 := by
    rw [map_neg,neg_mul,← show localJac 10 15 U V = _ from g.equation]
    unfold localJac
    ring
  have hs : Bound (inward 1 1) V (-3) := GD.light_ordinary h₂ (by decide)
    (c:=3) (by decide) (E:=15) (F:=10) (by decide) hj (neg_ne_zero.mpr g.jn)
  obtain ⟨T,ht,ht',he⟩ := (hP.frame hm hp h.firstBound hf).exchange g.nz hm hd t.first
  obtain ⟨S,hs',hs'',he'⟩ := (hQ.frame hm hq h.secondBound hs).exchange g.nz hm hd t.second
  refine exclude g ht hs' ?_ ht' hs''
  have hl : localJac 8 12 (light 2 U) (light 3 V) = MvPolynomial.C J*x K^18 := by
    have hu := inward_source hf hs g.equation
    rw [Int.cast_one,one_mul J] at hu
    exact hu
  have hx := Exchange.source (n:=9) (by decide : 0 < 2) hm.ne_zero he he' hl rfl
  norm_num at hx
  exact hx

end J2.WideNine
