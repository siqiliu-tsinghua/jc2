module

public import J2.ThreeEightyFour.TwelvePack
import J2.Twenty375.Lift
import J2.Seven.Shape

/-! # The six-degree table is forced by its square through row fourteen -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {T B N D E S : K[X]} {M H₁ H₂ : Plane K} {c : K}

def squarePart (T B N : K[X]) : Plane K :=
  vertical T^4+x K^2*(vertical T^2*vertical B)+x K^4*vertical N

def tailPart (T D E : K[X]) : Plane K :=
  vertical T^2*vertical D+x K^2*vertical E

def cubicPart (A L D : Plane K) : Plane K :=
  8*A^3+12*(x K^6*(A*L))+3*(x K^12*D^2)

omit [CharZero K] [IsAlgClosed K] in
theorem square_eq (hp : P = pack (T^6) (2*T^4*B) (T^2*(B^2+2*N)) (D+2*B*N) S)
    (c : K) :
    vertical T^2*adjustP P c =
      squarePart T B N^2+x K^6*tailPart T D (T^2*(S+C c)-N^2) := by
  simp only [adjustP,hp,pack,squarePart,tailPart,map_pow,map_mul,map_sub,map_add,
    map_ofNat,vertical_C]
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem short_square (T B N D E : K[X]) :
    x K^2 ∣ squarePart T B N*vertical D^2-tailPart T D E^2 := by
  refine ⟨(vertical T^2*vertical B+x K^2*vertical N)*vertical D^2-
    2*vertical T^2*vertical D*vertical E-x K^2*vertical E^2,?_⟩
  unfold squarePart tailPart
  ring

omit [CharZero K] [IsAlgClosed K] in
theorem cubic_square (ht : x K^2 ∣ H₁*M^2-H₂^2) :
    x K^14 ∣ cubicPart H₁ H₂ M^2-64*(H₁^2+x K^6*H₂)^3 := by
  obtain ⟨W,hw⟩ := ht
  refine ⟨48*H₁^2*W+x K^4*(72*H₁*H₂*M^2-64*H₂^3)+9*x K^10*M^4,?_⟩
  unfold cubicPart
  linear_combination 48*x K^12*H₁^2*hw

omit [CharZero K] [IsAlgClosed K] in
theorem cubic_bound (T B N D E : K[X]) :
    Bound (axis 0) (cubicPart (squarePart T B N) (tailPart T D E) (vertical D)) 12 := by
  have hx : Bound (axis 0) (x K) 1 := bound_x _ _
  have hv (A : K[X]) := (Twenty375.vbound A).1
  have h₁ : Bound (axis 0) (squarePart T B N) 4 :=
    (((hv T).pow 4).mono (by decide)).add
      (((hx.pow 2).mul (((hv T).pow 2).mul (hv B))).mono (by decide)) |>.add
      ((hx.pow 4).mul (hv N))
  have h₂ : Bound (axis 0) (tailPart T D E) 2 :=
    ((((hv T).pow 2).mul (hv D)).mono (by decide)).add ((hx.pow 2).mul (hv E))
  unfold cubicPart
  apply Bound.add
  · apply Bound.add
    · simpa using (h₁.pow 3).nat_mul 8
    simpa using ((hx.pow 6).mul (h₁.mul h₂)).nat_mul 12
  simpa using ((hx.pow 12).mul ((hv D).pow 2)).nat_mul 3

omit [IsAlgClosed K] in
theorem cubic_eq (ht : T ≠ 0)
    (hp : vertical T^2*P = squarePart T B N^2+x K^6*tailPart T D E)
    (hq : border Q = T^9) (hb : Bound (axis 0) Q 12)
    (hs : x K^14 ∣ Q^2-P^3) :
    8*(vertical T^3*Q) = cubicPart (squarePart T B N) (tailPart T D E) (vertical D) := by
  let A := cubicPart (squarePart T B N) (tailPart T D E) (vertical D)
  have he : border (8*(vertical T^3*Q)+A) ≠ 0 := by
    have hh : border (8*(vertical T^3*Q)+A) = 16*T^12 := by
      simp [A,cubicPart,squarePart,hq,map_ofNat]
      ring
    rw [hh]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
  have hd : Bound (axis 0) (8*(vertical T^3*Q)) 12 := by
    simpa using ((((Twenty375.vbound T).1.pow 3).mul hb).nat_mul 8)
  apply hd.equal_of_dvd (cubic_bound T B N D E) (i := 14) (by decide)
  apply x_pow_cancel_left he
  obtain ⟨W,hw⟩ := cubic_square (short_square T B N D E)
  rw [← hp] at hw
  obtain ⟨Z,hz⟩ := hs
  refine ⟨64*vertical T^6*Z-W,?_⟩
  unfold A
  linear_combination 64*vertical T^6*hz-hw

omit [IsAlgClosed K] [CharZero K] in
theorem adjust_bound (hp : Bound (axis 0) P 8) (hq : Bound (axis 0) Q 12) (a b : K) :
    Bound (axis 0) (adjustQ P Q a b) 12 := by
  have hx : Bound (axis 0) (x K) 1 := bound_x _ _
  exact (hq.sub (((hx.pow 4).mul hp).C_mul a)).sub ((hx.pow 12).C_mul b)

structure EvenPair (P Q : Plane K) (T B N D E : K[X]) (J : K) : Prop where
  nz : T ≠ 0
  quart : vertical T^2*P = squarePart T B N^2+x K^6*tailPart T D E
  sext : 8*(vertical T^3*Q) = cubicPart (squarePart T B N) (tailPart T D E) (vertical D)
  source : localJac 8 12 P Q = MvPolynomial.C J*x K^14

theorem Column.even_pair (h : Column P Q f J) (a : Attached P Q)
    (hc : (group f 3).card = 4) :
    let T := nodes (group f 3)
    ∃ B N D S : K[X], ∃ a b c : K,
      P = pack (T^6) (2*T^4*B) (T^2*(B^2+2*N)) (D+2*B*N) S ∧
      EvenPair (adjustP P c) (adjustQ P Q a b) T B N D (T^2*(S+C c)-N^2) J := by
  obtain ⟨B,N,D,S,hp⟩ := h.pack_data a hc
  obtain ⟨u,v,c,hs⟩ := (a.lift h).adjust
  have ht := (nodes_monic (group f 3)).ne_zero
  have hd := adjust_bound (P := P) (Q := Q)
    (bound_of_coeffX (fun i hi => a.ends.1 i (by omega)))
    (bound_of_coeffX (fun i hi => a.ends.2 i (by omega))) u v
  refine ⟨B,N,D,S,u,v,c,hp,ht,square_eq hp c,cubic_eq ht (square_eq hp c) ?_ hd hs,?_⟩
  · simp [adjustQ,h.second]
    conv_lhs => rw [(h.four hc).1,← pow_mul]
  rw [adjust_source]
  exact h.equation

end J2.ThreeEightyFour.Twelve
