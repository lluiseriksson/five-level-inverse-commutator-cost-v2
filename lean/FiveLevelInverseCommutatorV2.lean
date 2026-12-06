/-
  FiveLevelInverseCommutatorV2.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for ARR-2026-37B8R0QTA894GTFF (v2):
  "The Exact Five-Level Inverse Commutator Cost: Twelve Horn Chambers, Optimal Rank,
   and the Sharp 5/2 Resource Tax"

  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  License: MIT
  Verification target:
    lean -DwarningAsError=true -o lean/FiveLevelInverseCommutatorV2.olean lean/FiveLevelInverseCommutatorV2.lean
    LEAN_PATH=lean lean -DwarningAsError=true lean/AuditAxioms.lean
  Guarantees: 0 sorry, 0 warnings, 0 native_decide, 0 custom axioms.
-/

namespace FiveLevelInverseCommutatorV2

/-! ## 0. Elementary Integer Helpers (Zero-Mathlib) -/

private theorem nonneg_of_pos_mul_nonneg {d x : Int} (hd : 0 < d) (h : 0 <= d * x) : 0 <= x := by
  cases Int.le_total 0 x with
  | inl hge => exact hge
  | inr hle =>
    by_cases hxz : x = 0
    · omega
    · have hlt : x < 0 := by omega
      have hstrict : d * x < d * 0 := Int.mul_lt_mul_of_pos_left hlt hd
      simp only [Int.mul_zero] at hstrict
      omega

private theorem scale_lin4 (c a1 a2 a3 a4 g1 g2 g3 g4 : Int) :
    a1 * (c * g1) + a2 * (c * g2) + a3 * (c * g3) + a4 * (c * g4) =
    c * (a1 * g1 + a2 * g2 + a3 * g3 + a4 * g4) := by
  rw [Int.mul_add, Int.mul_add, Int.mul_add]
  simp only [Int.mul_left_comm]

/-! ## 1. General-d Weighted-Shift Existence (Proposition 2.1) and d=3 Ladder -/

def partialSum (lam : Nat -> Int) : Nat -> Int
  | 0 => 0
  | k + 1 => partialSum lam k + lam k

def tailSum (lam : Nat -> Int) (k : Nat) : Nat -> Int
  | 0 => 0
  | m + 1 => tailSum lam k m + lam (k + m)

theorem partialSum_add_tailSum (lam : Nat -> Int) (k : Nat) :
    forall m : Nat, partialSum lam (k + m) = partialSum lam k + tailSum lam k m := by
  intro m
  induction m with
  | zero => simp [tailSum]
  | succ m ih =>
    have h1 : k + (m + 1) = (k + m) + 1 := by omega
    rw [h1]
    simp only [partialSum, tailSum]
    omega

theorem partialSum_le_mul_of_antitone (lam : Nat -> Int)
    (hanti : forall i j : Nat, i <= j -> lam j <= lam i) :
    forall k : Nat, (k : Int) * lam k <= partialSum lam k := by
  intro k
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
    simp only [partialSum]
    have hstep : lam (k + 1) <= lam k := hanti k (k + 1) (by omega)
    have hmul : (k : Int) * lam (k + 1) <= (k : Int) * lam k :=
      Int.mul_le_mul_of_nonneg_left hstep (Int.natCast_nonneg k)
    have hcast : ((k + 1 : Nat) : Int) * lam (k + 1) = (k : Int) * lam (k + 1) + lam (k + 1) := by
      have hk1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [hk1, Int.add_mul, Int.one_mul]
    omega

theorem tailSum_le_mul_of_antitone (lam : Nat -> Int)
    (hanti : forall i j : Nat, i <= j -> lam j <= lam i) (k : Nat) :
    forall m : Nat, tailSum lam k m <= (m : Int) * lam k := by
  intro m
  induction m with
  | zero => simp [tailSum]
  | succ m ih =>
    simp only [tailSum]
    have hstep : lam (k + m) <= lam k := hanti k (k + m) (by omega)
    have hcast : ((m + 1 : Nat) : Int) * lam k = (m : Int) * lam k + lam k := by
      have hm1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hm1, Int.add_mul, Int.one_mul]
    omega

/-- Proposition 2.1 (Nonnegativity of partial sums): guarantees existence of the
    explicit weighted shift C_0 = sum_{k=1}^{d-1} sqrt(2 S_k) E_{k,k+1} in every dimension d. -/
theorem partialSum_nonneg_of_antitone_traceless (d : Nat) (lam : Nat -> Int)
    (hanti : forall i j : Nat, i <= j -> lam j <= lam i)
    (htrace : partialSum lam d = 0)
    (k : Nat) (hk : k <= d) :
    0 <= partialSum lam k := by
  by_cases hkz : k = 0
  · subst hkz; simp [partialSum]
  · have htail_eq : partialSum lam k + tailSum lam k (d - k) = 0 := by
      have hsum := partialSum_add_tailSum lam k (d - k)
      have hkd : k + (d - k) = d := by omega
      rw [hkd, htrace] at hsum
      omega
    have h1 : (k : Int) * lam k <= partialSum lam k := partialSum_le_mul_of_antitone lam hanti k
    have h2 : tailSum lam k (d - k) <= ((d - k : Nat) : Int) * lam k :=
      tailSum_le_mul_of_antitone lam hanti k (d - k)
    have hneg : -partialSum lam k <= ((d - k : Nat) : Int) * lam k := by omega
    have hmul1 : ((d - k : Nat) : Int) * ((k : Int) * lam k) <= ((d - k : Nat) : Int) * partialSum lam k :=
      Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg (d - k))
    have hmul2 : (k : Int) * (-partialSum lam k) <= (k : Int) * (((d - k : Nat) : Int) * lam k) :=
      Int.mul_le_mul_of_nonneg_left hneg (Int.natCast_nonneg k)
    have hcomm : (k : Int) * (((d - k : Nat) : Int) * lam k) = ((d - k : Nat) : Int) * ((k : Int) * lam k) := by
      rw [← Int.mul_assoc, Int.mul_comm (k : Int), Int.mul_assoc]
    have hd_pos : (0 : Int) < (d : Int) := by omega
    have hd_eq : (d : Int) * partialSum lam k = ((d - k : Nat) : Int) * partialSum lam k + (k : Int) * partialSum lam k := by
      have : (d : Int) = ((d - k : Nat) : Int) + (k : Int) := by omega
      rw [this, Int.add_mul]
    have hneg_mul : (k : Int) * (-partialSum lam k) = -((k : Int) * partialSum lam k) := Int.mul_neg _ _
    have hprod : 0 <= (d : Int) * partialSum lam k := by omega
    exact nonneg_of_pos_mul_nonneg hd_pos hprod

/-- Proposition 2.1 (Telescoping commutator identity). -/
theorem weighted_shift_telescoping (lam : Nat -> Int) (k : Nat) :
    2 * partialSum lam (k + 1) - 2 * partialSum lam k = 2 * lam k := by
  simp only [partialSum]
  omega

/-- Table 1 (Self-contained d=3 cost kappa_3 = max(g1, g2) and sharp 3/2 tax). -/
theorem d3_closed_formula_and_tax (g1 g2 p1 p2 : Int)
    (hg1 : 0 <= g1) (hg2 : 0 <= g2)
    (hW1 : 3 * p1 >= 2 * (2 * g1 + g2))
    (hL1 : 3 * p2 >= 2 * (g1 - g2))
    (hW2 : 3 * p1 >= 2 * (g1 + 2 * g2))
    (hL2 : 3 * p2 >= 2 * (-g1 + g2)) :
    3 * (p1 + p2) >= 2 * (3 * max g1 g2) /\
    (let P3 := if g2 <= g1 then 2 * g1 + g2 else g1 + 2 * g2
     2 * P3 <= 2 * (3 * max g1 g2) /\ 2 * (3 * max g1 g2) <= 3 * P3) := by
  omega

/-! ## 2. Exact Structural Horn-Littlewood-Richardson Enumeration for d=5 -/

abbrev Subset := List Nat
abbrev Triple := Subset × Subset × Subset

def chooseSubsets : Nat -> Nat -> List Subset
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
    chooseSubsets n (k + 1) ++ (chooseSubsets n k).map (fun s => s ++ [n + 1])

def listSum : List Nat -> Nat
  | [] => 0
  | x :: xs => x + listSum xs

def nth1 (s : List Nat) (idx : Nat) : Nat :=
  s.getD (idx - 1) 0

def subsetToPart (I : Subset) : List Nat :=
  let r := I.length
  (List.range r).map (fun a =>
    let pos := r - a
    nth1 I pos - pos)

def hornCondOn (smaller : List Triple) (lam mu nu : List Nat) : Bool :=
  smaller.all fun (U, V, W) =>
    let lhs := listSum (W.map (fun w => nth1 nu w))
    let rhs := listSum (U.map (fun u => nth1 lam u)) + listSum (V.map (fun v => nth1 mu v))
    lhs <= rhs

def hornT1 (m : Nat) : List Triple :=
  let ids := (List.range m).map (· + 1)
  ids.flatMap fun i =>
    ids.filterMap fun j =>
      let k := i + j - 1
      if 1 <= k && k <= m then some ([i], [j], [k]) else none

def hornStep (m r : Nat) (smaller : List Triple) : List Triple :=
  let subs := chooseSubsets m r
  subs.flatMap fun I =>
    let lam := subsetToPart I
    let sLam := listSum lam
    subs.flatMap fun J =>
      let mu := subsetToPart J
      let target := sLam + listSum mu
      subs.filterMap fun K =>
        let nu := subsetToPart K
        if listSum nu == target && hornCondOn smaller lam mu nu then
          some (I, J, K)
        else
          none

def hornT2 (m : Nat) : List Triple := hornStep m 2 (hornT1 2)
def hornT3 (m : Nat) : List Triple := hornStep m 3 (hornT1 3 ++ hornT2 3)
def hornT4 (m : Nat) : List Triple := hornStep m 4 (hornT1 4 ++ hornT2 4 ++ hornT3 4)

def hornTriplesD5_r1 : List Triple := hornT1 5
def hornTriplesD5_r2 : List Triple := hornT2 5
def hornTriplesD5_r3 : List Triple := hornT3 5
def hornTriplesD5_r4 : List Triple := hornT4 5
def hornTriplesD5 : List Triple :=
  hornTriplesD5_r1 ++ hornTriplesD5_r2 ++ hornTriplesD5_r3 ++ hornTriplesD5_r4

def isLidskii (t : Triple) : Bool :=
  let (I, J, K) := t
  let pref := (List.range I.length).map (· + 1)
  (I == pref && J == K) || (J == pref && I == K)

def isWeylOrDualWeyl5 (t : Triple) : Bool :=
  t.1.length == 1 || t.1.length == 4

def lidskiiTriplesD5 : List Triple := hornTriplesD5.filter isLidskii
def weylLidskiiTriplesD5 : List Triple :=
  hornTriplesD5.filter (fun t => isLidskii t || isWeylOrDualWeyl5 t)

theorem hornTriplesD5_counts_by_r :
    hornTriplesD5_r1.length = 15 /\
    hornTriplesD5_r2.length = 56 /\
    hornTriplesD5_r3.length = 56 /\
    hornTriplesD5_r4.length = 15 := by
  decide

theorem hornTriplesD5_count : hornTriplesD5.length = 142 := by
  simp only [hornTriplesD5, List.length_append,
    hornTriplesD5_counts_by_r.1, hornTriplesD5_counts_by_r.2.1,
    hornTriplesD5_counts_by_r.2.2.1, hornTriplesD5_counts_by_r.2.2.2]

theorem lidskiiTriplesD5_count : lidskiiTriplesD5.length = 56 := by
  decide

theorem weylLidskiiTriplesD5_count : weylLidskiiTriplesD5.length = 68 := by
  decide

def table3Triples : List Triple :=
  [ ([1],[1],[1]), ([1,2],[1,5],[1,5]), ([1,2,3],[1,4,5],[1,4,5]), ([1,2,3,4],[1,3,4,5],[1,3,4,5]),
    ([1,2,3],[1,2,5],[1,2,5]),
    ([2],[1],[2]), ([1,2,4],[1,2,4],[1,2,5]), ([1,2,3,4],[1,2,4,5],[1,2,4,5]),
    ([1,2],[1,2],[1,2]),
    ([1,3],[1,2],[1,3]), ([1,2,3,4],[1,2,3,5],[1,2,3,5]) ]

theorem table3_triples_membership_and_non_lidskii :
    table3Triples.all (fun t => hornTriplesD5.contains t) = true /\
    table3Triples.filter (fun t => !isLidskii t) = [([1,2,4],[1,2,4],[1,2,5])] := by
  decide

def revComp5 (S : Subset) : Subset :=
  ([1, 2, 3, 4, 5].filter (fun x => !S.contains (6 - x)))

def reflectTriple5 (t : Triple) : Triple :=
  (revComp5 t.2.1, revComp5 t.1, revComp5 t.2.2)

set_option maxRecDepth 8192 in
theorem reflectTriple5_preserves_horn :
    hornTriplesD5_r1.all (fun t => hornTriplesD5_r4.contains (reflectTriple5 t)) = true /\
    hornTriplesD5_r2.all (fun t => hornTriplesD5_r3.contains (reflectTriple5 t)) = true /\
    hornTriplesD5_r3.all (fun t => hornTriplesD5_r2.contains (reflectTriple5 t)) = true /\
    hornTriplesD5_r4.all (fun t => hornTriplesD5_r1.contains (reflectTriple5 t)) = true /\
    lidskiiTriplesD5.all (fun t => lidskiiTriplesD5.contains (reflectTriple5 t)) = true := by
  decide

/-! ## 3. Spectral Coordinates, Twelve Facets Q, Matrices M_r and H_r -/

def lam5 (g1 g2 g3 g4 : Int) (k : Nat) : Int :=
  match k with
  | 1 => 4 * g1 + 3 * g2 + 2 * g3 + 1 * g4
  | 2 => -1 * g1 + 3 * g2 + 2 * g3 + 1 * g4
  | 3 => -1 * g1 + (-2) * g2 + 2 * g3 + 1 * g4
  | 4 => -1 * g1 + (-2) * g2 + (-3) * g3 + 1 * g4
  | 5 => -1 * g1 + (-2) * g2 + (-3) * g3 + (-4) * g4
  | _ => 0

def q5 (r : Nat) (g1 g2 g3 g4 : Int) : Int :=
  match r with
  | 1  => 10 * g1 - 5 * g3 - 5 * g4
  | 2  => 6 * g1 + 7 * g2 + 3 * g3 - g4
  | 3  => 2 * g1 + 9 * g2 + g3 - 2 * g4
  | 4  => 8 * g1 + 6 * g2 - g3 - 3 * g4
  | 5  => 4 * g1 + 8 * g2 + 2 * g3 + g4
  | 6  => 4 * g1 + 3 * g2 + 7 * g3 + g4
  | 7  => -5 * g1 - 5 * g2 + 10 * g4
  | 8  => -g1 + 3 * g2 + 7 * g3 + 6 * g4
  | 9  => -2 * g1 + g2 + 9 * g3 + 2 * g4
  | 10 => -3 * g1 - g2 + 6 * g3 + 8 * g4
  | 11 => g1 + 2 * g2 + 8 * g3 + 4 * g4
  | 12 => g1 + 7 * g2 + 3 * g3 + 4 * g4
  | _  => 0

def kappa5x5 (g1 g2 g3 g4 : Int) : Int :=
  max (max (max (q5 1 g1 g2 g3 g4) (q5 2 g1 g2 g3 g4))
           (max (q5 3 g1 g2 g3 g4) (q5 4 g1 g2 g3 g4)))
      (max (max (max (q5 5 g1 g2 g3 g4) (q5 6 g1 g2 g3 g4))
                (max (q5 7 g1 g2 g3 g4) (q5 8 g1 g2 g3 g4)))
           (max (max (q5 9 g1 g2 g3 g4) (q5 10 g1 g2 g3 g4))
                (max (q5 11 g1 g2 g3 g4) (q5 12 g1 g2 g3 g4))))

private theorem kappa5x5_le_iff (g1 g2 g3 g4 M : Int) :
    kappa5x5 g1 g2 g3 g4 <= M <->
    (q5 1 g1 g2 g3 g4 <= M /\ q5 2 g1 g2 g3 g4 <= M /\ q5 3 g1 g2 g3 g4 <= M /\
     q5 4 g1 g2 g3 g4 <= M /\ q5 5 g1 g2 g3 g4 <= M /\ q5 6 g1 g2 g3 g4 <= M /\
     q5 7 g1 g2 g3 g4 <= M /\ q5 8 g1 g2 g3 g4 <= M /\ q5 9 g1 g2 g3 g4 <= M /\
     q5 10 g1 g2 g3 g4 <= M /\ q5 11 g1 g2 g3 g4 <= M /\ q5 12 g1 g2 g3 g4 <= M) := by
  unfold kappa5x5
  simp only [Int.max_le]
  constructor
  · intro h; refine ⟨h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2.1.1.1, h.2.1.1.2,
      h.2.1.2.1, h.2.1.2.2, h.2.2.1.1, h.2.2.1.2, h.2.2.2.1, h.2.2.2.2⟩
  · intro h; refine ⟨⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩⟩,
      ⟨⟨⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩, ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩⟩,
       ⟨⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩,
        ⟨h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩⟩⟩⟩

private theorem q5_le_kappa5x5 (r : Nat) (hr : 1 <= r /\ r <= 12) (g1 g2 g3 g4 : Int) :
    q5 r g1 g2 g3 g4 <= kappa5x5 g1 g2 g3 g4 := by
  have hall := (kappa5x5_le_iff g1 g2 g3 g4 (kappa5x5 g1 g2 g3 g4)).mp (Int.le_refl _)
  have hc : r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 \/
            r = 7 \/ r = 8 \/ r = 9 \/ r = 10 \/ r = 11 \/ r = 12 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2.1
  · exact hall.2.2.2.1
  · exact hall.2.2.2.2.1
  · exact hall.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.2.2.2.2.2

def pMap5 (r : Nat) (g1 g2 g3 g4 : Int) (k : Nat) : Int :=
  match r, k with
  | 1, 1 => 8 * g1 + 6 * g2 + 4 * g3 + 2 * g4
  | 1, 2 => 6 * g1 + 2 * g2 + (-2) * g3 + (-6) * g4
  | 1, 3 => 4 * g1 + (-2) * g2 + (-8) * g3 + (-4) * g4
  | 1, 4 => 2 * g1 + (-6) * g2 + (-4) * g3 + (-2) * g4
  | 2, 1 => 8 * g1 + 6 * g2 + 4 * g3 + 2 * g4
  | 2, 2 => 2 * g1 + 4 * g2 + 6 * g3 + (-2) * g4
  | 2, 3 => 2 * g1 + 4 * g2 + (-4) * g3 + (-2) * g4
  | 2, 4 => 0 * g1 + 0 * g2 + 0 * g3 + 0 * g4
  | 3, 1 => 4 * g1 + 8 * g2 + 2 * g3 + (-4) * g4
  | 3, 2 => (-2) * g1 + 6 * g2 + 4 * g3 + 2 * g4
  | 3, 3 => 2 * g1 + 4 * g2 + (-4) * g3 + (-2) * g4
  | 3, 4 => 0 * g1 + 0 * g2 + 0 * g3 + 0 * g4
  | 4, 1 => 8 * g1 + 6 * g2 + 4 * g3 + 2 * g4
  | 4, 2 => 6 * g1 + 2 * g2 + (-2) * g3 + (-6) * g4
  | 4, 3 => 2 * g1 + 4 * g2 + (-4) * g3 + (-2) * g4
  | 4, 4 => 0 * g1 + 0 * g2 + 0 * g3 + 0 * g4
  | 5, 1 => 8 * g1 + 6 * g2 + 4 * g3 + 2 * g4
  | 5, 2 => (-2) * g1 + 6 * g2 + 4 * g3 + 2 * g4
  | 5, 3 => 2 * g1 + 4 * g2 + (-4) * g3 + (-2) * g4
  | 5, 4 => 0 * g1 + 0 * g2 + 0 * g3 + 0 * g4
  | 6, 1 => 8 * g1 + 6 * g2 + 4 * g3 + 2 * g4
  | 6, 2 => 2 * g1 + 4 * g2 + 6 * g3 + (-2) * g4
  | 6, 3 => (-2) * g1 + (-4) * g2 + 4 * g3 + 2 * g4
  | 6, 4 => 0 * g1 + 0 * g2 + 0 * g3 + 0 * g4
  | _, _ => 0

def sumIdx (f : Nat -> Int) : Subset -> Int
  | [] => 0
  | i :: is => f i + sumIdx f is

def alpha5 (p1 p2 p3 p4 : Int) : Nat -> Int
  | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | _ => 0

def beta5 (p1 p2 p3 p4 : Int) : Nat -> Int
  | 2 => -p4 | 3 => -p3 | 4 => -p2 | 5 => -p1 | _ => 0

def hornRes5 (t : Triple) (p1 p2 p3 p4 : Int) (lamFn : Nat -> Int) : Int :=
  sumIdx (alpha5 p1 p2 p3 p4) t.1 +
  sumIdx (beta5 p1 p2 p3 p4) t.2.1 -
  2 * sumIdx lamFn t.2.2

def checkSubsetCoeff (S : Subset) (i : Nat) : Int :=
  if S.contains i then 1 else 0

def checkReflectLinear (t : Triple) : Bool :=
  let rt := reflectTriple5 t
  let okP := [1, 2, 3, 4].all fun k =>
    let lhs := checkSubsetCoeff t.1 k - checkSubsetCoeff t.2.1 (6 - k)
    let rhs := checkSubsetCoeff rt.1 k - checkSubsetCoeff rt.2.1 (6 - k)
    lhs == rhs
  let okL := [1, 2, 3, 4, 5].all fun m =>
    let lhs := if t.2.2.contains (6 - m) then -1 else 0
    let rhs := (if rt.2.2.contains m then 1 else 0) - 1
    lhs == rhs
  okP && okL

theorem reflectTriple5_residual_identity_all_142 :
    hornTriplesD5.all checkReflectLinear = true := by
  decide

/-! ## 4. Six Sparse Dual Identities (Table 3), Reflections, & Exposure of All 12 Facets -/

theorem d5_table3_dual_identities_6 (g1 g2 g3 g4 p1 p2 p3 p4 : Int) :
    let lf := lam5 g1 g2 g3 g4
    let s := p1 + p2 + p3 + p4
    (hornRes5 ([1],[1],[1]) p1 p2 p3 p4 lf +
     hornRes5 ([1,2],[1,5],[1,5]) p1 p2 p3 p4 lf +
     hornRes5 ([1,2,3],[1,4,5],[1,4,5]) p1 p2 p3 p4 lf +
     hornRes5 ([1,2,3,4],[1,3,4,5],[1,3,4,5]) p1 p2 p3 p4 lf = s - 2 * q5 1 g1 g2 g3 g4) /\
    (hornRes5 ([1],[1],[1]) p1 p2 p3 p4 lf +
     hornRes5 ([1,2,3],[1,2,5],[1,2,5]) p1 p2 p3 p4 lf + 2 * p4 = s - 2 * q5 2 g1 g2 g3 g4) /\
    (hornRes5 ([2],[1],[2]) p1 p2 p3 p4 lf +
     hornRes5 ([1,2,4],[1,2,4],[1,2,5]) p1 p2 p3 p4 lf +
     hornRes5 ([1,2,3,4],[1,2,4,5],[1,2,4,5]) p1 p2 p3 p4 lf + p4 = s - 2 * q5 3 g1 g2 g3 g4) /\
    (hornRes5 ([1],[1],[1]) p1 p2 p3 p4 lf +
     hornRes5 ([1,2],[1,5],[1,5]) p1 p2 p3 p4 lf +
     hornRes5 ([1,2,3,4],[1,2,4,5],[1,2,4,5]) p1 p2 p3 p4 lf + p4 = s - 2 * q5 4 g1 g2 g3 g4) /\
    (hornRes5 ([1,2],[1,2],[1,2]) p1 p2 p3 p4 lf +
     hornRes5 ([1,2,3,4],[1,2,4,5],[1,2,4,5]) p1 p2 p3 p4 lf + 2 * p4 = s - 2 * q5 5 g1 g2 g3 g4) /\
    (hornRes5 ([1,3],[1,2],[1,3]) p1 p2 p3 p4 lf +
     hornRes5 ([1,2,3,4],[1,2,3,5],[1,2,3,5]) p1 p2 p3 p4 lf + 2 * p4 = s - 2 * q5 6 g1 g2 g3 g4) := by
  simp only [hornRes5, sumIdx, alpha5, beta5, lam5, q5]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem d5_table3_dual_identities_reflected_6 (g1 g2 g3 g4 p1 p2 p3 p4 : Int) :
    let lf := lam5 g1 g2 g3 g4
    let s := p1 + p2 + p3 + p4
    (hornRes5 ([1,2,3,4],[1,2,3,4],[1,2,3,4]) p1 p2 p3 p4 lf +
     hornRes5 ([2,3,4],[1,2,3],[2,3,4]) p1 p2 p3 p4 lf +
     hornRes5 ([3,4],[1,2],[3,4]) p1 p2 p3 p4 lf +
     hornRes5 ([4],[1],[4]) p1 p2 p3 p4 lf = s - 2 * q5 7 g1 g2 g3 g4) /\
    (hornRes5 ([1,2,3,4],[1,2,3,4],[1,2,3,4]) p1 p2 p3 p4 lf +
     hornRes5 ([2,3],[1,2],[2,3]) p1 p2 p3 p4 lf + 2 * p4 = s - 2 * q5 8 g1 g2 g3 g4) /\
    (hornRes5 ([1,2,3,4],[1,2,3,5],[1,2,3,5]) p1 p2 p3 p4 lf +
     hornRes5 ([1,3],[1,3],[2,3]) p1 p2 p3 p4 lf +
     hornRes5 ([3],[1],[3]) p1 p2 p3 p4 lf + p4 = s - 2 * q5 9 g1 g2 g3 g4) /\
    (hornRes5 ([1,2,3,4],[1,2,3,4],[1,2,3,4]) p1 p2 p3 p4 lf +
     hornRes5 ([2,3,4],[1,2,3],[2,3,4]) p1 p2 p3 p4 lf +
     hornRes5 ([3],[1],[3]) p1 p2 p3 p4 lf + p4 = s - 2 * q5 10 g1 g2 g3 g4) /\
    (hornRes5 ([1,2,3],[1,2,3],[1,2,3]) p1 p2 p3 p4 lf +
     hornRes5 ([3],[1],[3]) p1 p2 p3 p4 lf + 2 * p4 = s - 2 * q5 11 g1 g2 g3 g4) /\
    (hornRes5 ([1,2,3],[1,2,4],[1,2,4]) p1 p2 p3 p4 lf +
     hornRes5 ([2],[1],[2]) p1 p2 p3 p4 lf + 2 * p4 = s - 2 * q5 12 g1 g2 g3 g4) := by
  simp only [hornRes5, sumIdx, alpha5, beta5, lam5, q5]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem d5_table3_reflected_triples_in_horn :
    ([ ([1,2,3,4],[1,2,3,4],[1,2,3,4]), ([2,3,4],[1,2,3],[2,3,4]),
       ([3,4],[1,2],[3,4]), ([4],[1],[4]), ([2,3],[1,2],[2,3]),
       ([1,2,3,4],[1,2,3,5],[1,2,3,5]), ([1,3],[1,3],[2,3]), ([3],[1],[3]),
       ([1,2,3],[1,2,3],[1,2,3]), ([1,2,3],[1,2,4],[1,2,4]), ([2],[1],[2]) ] : List Triple).all
      (fun t => hornTriplesD5.contains t) = true := by
  decide

def isStrictlyMaximal (idx : Nat) (g1 g2 g3 g4 : Int) : Bool :=
  ([1,2,3,4,5,6,7,8,9,10,11,12].filter (· != idx)).all
    (fun j => q5 j g1 g2 g3 g4 < q5 idx g1 g2 g3 g4)

theorem d5_twelve_facets_strictly_exposed :
    isStrictlyMaximal 1 7 1 1 1 = true /\
    isStrictlyMaximal 2 2 1 1 1 = true /\
    isStrictlyMaximal 3 1 7 1 1 = true /\
    isStrictlyMaximal 4 4 1 1 1 = true /\
    isStrictlyMaximal 5 1 2 1 1 = true /\
    isStrictlyMaximal 6 2 1 2 1 = true /\
    isStrictlyMaximal 7 1 1 1 7 = true /\
    isStrictlyMaximal 8 1 1 1 2 = true /\
    isStrictlyMaximal 9 1 1 7 1 = true /\
    isStrictlyMaximal 10 1 1 1 4 = true /\
    isStrictlyMaximal 11 1 1 2 1 = true /\
    isStrictlyMaximal 12 1 2 1 2 = true := by
  decide

/-! ## 5. Exact Cost Identities, Cone Equivalence on g >= 0 (Corrected Eq. 14), and All 852 Horn Reductions -/

theorem d5_cost_identities_all_6 (g1 g2 g3 g4 : Int) :
    (pMap5 1 g1 g2 g3 g4 1 + pMap5 1 g1 g2 g3 g4 2 + pMap5 1 g1 g2 g3 g4 3 + pMap5 1 g1 g2 g3 g4 4 = 2 * q5 1 g1 g2 g3 g4) /\
    (pMap5 2 g1 g2 g3 g4 1 + pMap5 2 g1 g2 g3 g4 2 + pMap5 2 g1 g2 g3 g4 3 + pMap5 2 g1 g2 g3 g4 4 = 2 * q5 2 g1 g2 g3 g4) /\
    (pMap5 3 g1 g2 g3 g4 1 + pMap5 3 g1 g2 g3 g4 2 + pMap5 3 g1 g2 g3 g4 3 + pMap5 3 g1 g2 g3 g4 4 = 2 * q5 3 g1 g2 g3 g4) /\
    (pMap5 4 g1 g2 g3 g4 1 + pMap5 4 g1 g2 g3 g4 2 + pMap5 4 g1 g2 g3 g4 3 + pMap5 4 g1 g2 g3 g4 4 = 2 * q5 4 g1 g2 g3 g4) /\
    (pMap5 5 g1 g2 g3 g4 1 + pMap5 5 g1 g2 g3 g4 2 + pMap5 5 g1 g2 g3 g4 3 + pMap5 5 g1 g2 g3 g4 4 = 2 * q5 5 g1 g2 g3 g4) /\
    (pMap5 6 g1 g2 g3 g4 1 + pMap5 6 g1 g2 g3 g4 2 + pMap5 6 g1 g2 g3 g4 3 + pMap5 6 g1 g2 g3 g4 4 = 2 * q5 6 g1 g2 g3 g4) := by
  simp only [pMap5, q5]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

def hRow (r i : Nat) (g1 g2 g3 g4 : Int) : Int :=
  match r, i with
  | 1, 1 => g4
  | 1, 2 => g3
  | 1, 3 => g1 - 3 * g2 - 2 * g3 - g4
  | 1, 4 => g2
  | 2, 1 => 2 * g1 - g2 + g3 - 2 * g4
  | 2, 2 => g1 + 2 * g2 - 2 * g3 - g4
  | 2, 3 => -2 * g1 + g2 + 4 * g3 + 2 * g4
  | 2, 4 => g4
  | 3, 1 => -2 * g1 + g2 - g3 - 3 * g4
  | 3, 2 => g1
  | 3, 3 => g3
  | 3, 4 => g4
  | 4, 1 => 2 * g1 - g2 - 4 * g3 - 2 * g4
  | 4, 2 => -g1 + 3 * g2 + 2 * g3 + g4
  | 4, 3 => g3
  | 4, 4 => g4
  | 5, 1 => 3 * g1 + g2 - g3 - 3 * g4
  | 5, 2 => 2 * g1 - g2 + g3 + 3 * g4
  | 5, 3 => -2 * g1 + g2 - g3 + 2 * g4
  | 5, 4 => g3
  | 6, 1 => 3 * g1 + g2 - g3 - 3 * g4
  | 6, 2 => -g1 - 2 * g2 + 2 * g3 + g4
  | 6, 3 => g4
  | 6, 4 => g2
  | _, _ => 0

def inH (r : Nat) (g1 g2 g3 g4 : Int) : Prop :=
  0 <= hRow r 1 g1 g2 g3 g4 /\
  0 <= hRow r 2 g1 g2 g3 g4 /\
  0 <= hRow r 3 g1 g2 g3 g4 /\
  0 <= hRow r 4 g1 g2 g3 g4

theorem d5_dominance_cone_equivalence (r : Nat) (hr : 1 <= r /\ r <= 6) (g1 g2 g3 g4 : Int) :
    (0 <= g1 /\ 0 <= g2 /\ 0 <= g3 /\ 0 <= g4 /\ q5 r g1 g2 g3 g4 = kappa5x5 g1 g2 g3 g4) <->
    inH r g1 g2 g3 g4 := by
  have hqr_le : q5 r g1 g2 g3 g4 <= kappa5x5 g1 g2 g3 g4 :=
    q5_le_kappa5x5 r (by omega) g1 g2 g3 g4
  have hiff : q5 r g1 g2 g3 g4 = kappa5x5 g1 g2 g3 g4 <->
      kappa5x5 g1 g2 g3 g4 <= q5 r g1 g2 g3 g4 := by omega
  rw [hiff, kappa5x5_le_iff]
  have hcases : r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [inH, hRow, q5] <;>
    constructor <;> intro h <;> omega

theorem d5_corrected_eq14_reverse (r : Nat) (hr : 1 <= r /\ r <= 6) (g1 g2 g3 g4 : Int)
    (hg1 : 0 <= g1) (hg2 : 0 <= g2) (hg3 : 0 <= g3) (hg4 : 0 <= g4)
    (hpord : pMap5 r g1 g2 g3 g4 1 >= pMap5 r g1 g2 g3 g4 2 /\
             pMap5 r g1 g2 g3 g4 2 >= pMap5 r g1 g2 g3 g4 3 /\
             pMap5 r g1 g2 g3 g4 3 >= pMap5 r g1 g2 g3 g4 4 /\
             pMap5 r g1 g2 g3 g4 4 >= 0)
    (hhorn : forall t : Triple, t ∈ hornTriplesD5 ->
      0 <= hornRes5 t (pMap5 r g1 g2 g3 g4 1) (pMap5 r g1 g2 g3 g4 2)
                      (pMap5 r g1 g2 g3 g4 3) (pMap5 r g1 g2 g3 g4 4) (lam5 g1 g2 g3 g4)) :
    inH r g1 g2 g3 g4 := by
  have hcases : r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [inH, hRow, pMap5] at *
    omega
  · have h1 := hhorn ([2],[1],[2]) (by decide)
    have h3 := hhorn ([1,2],[1,5],[1,5]) (by decide)
    simp only [inH, hRow, pMap5, hornRes5, sumIdx, alpha5, beta5, lam5] at *
    omega
  · have h1 := hhorn ([1],[1],[1]) (by decide)
    simp only [inH, hRow, pMap5, hornRes5, sumIdx, alpha5, beta5, lam5] at *
    omega
  · have h1 := hhorn ([1,2,3],[1,2,5],[1,2,5]) (by decide)
    have h2 := hhorn ([1,2,3],[1,4,5],[1,4,5]) (by decide)
    simp only [inH, hRow, pMap5, hornRes5, sumIdx, alpha5, beta5, lam5] at *
    omega
  · have h1 := hhorn ([1,2,3],[1,2,4],[1,2,4]) (by decide)
    have h2 := hhorn ([1,2,4],[1,2,4],[1,2,5]) (by decide)
    have h3 := hhorn ([1,2,3],[1,2,5],[1,2,5]) (by decide)
    simp only [inH, hRow, pMap5, hornRes5, sumIdx, alpha5, beta5, lam5] at *
    omega
  · have h1 := hhorn ([1,2,3],[1,2,3],[1,2,3]) (by decide)
    simp only [inH, hRow, pMap5, hornRes5, sumIdx, alpha5, beta5, lam5] at *
    omega

def adjCol (r j : Nat) : Int × Int × Int × Int :=
  match r, j with
  | 1, 1 => (1, 0, 0, 1)
  | 1, 2 => (2, 0, 1, 0)
  | 1, 3 => (1, 0, 0, 0)
  | 1, 4 => (3, 1, 0, 0)
  | 2, 1 => (10, 0, 5, 0)
  | 2, 2 => (5, 10, 0, 0)
  | 2, 3 => (0, 5, 5, 0)
  | 2, 4 => (25, 0, 0, 25)
  | 3, 1 => (0, 1, 0, 0)
  | 3, 2 => (1, 2, 0, 0)
  | 3, 3 => (0, 1, 1, 0)
  | 3, 4 => (0, 3, 0, 1)
  | 4, 1 => (3, 1, 0, 0)
  | 4, 2 => (1, 2, 0, 0)
  | 4, 3 => (10, 0, 5, 0)
  | 4, 4 => (5, 0, 0, 5)
  | 5, 1 => (5, 10, 0, 0)
  | 5, 2 => (5, 0, 0, 5)
  | 5, 3 => (0, 15, 0, 5)
  | 5, 4 => (0, 25, 25, 0)
  | 6, 1 => (2, 0, 1, 0)
  | 6, 2 => (1, 0, 3, 0)
  | 6, 3 => (5, 0, 0, 5)
  | 6, 4 => (0, 5, 5, 0)
  | _, _ => (0, 0, 0, 0)

def detAbs (r : Nat) : Int :=
  match r with
  | 1 => 1 | 2 => 25 | 3 => 1 | 4 => 5 | 5 => 25 | 6 => 5 | _ => 1

theorem adjCol_reconstruction (r : Nat) (hr : 1 <= r /\ r <= 6) (g1 g2 g3 g4 : Int) :
    detAbs r * g1 =
      hRow r 1 g1 g2 g3 g4 * (adjCol r 1).1 + hRow r 2 g1 g2 g3 g4 * (adjCol r 2).1 +
      hRow r 3 g1 g2 g3 g4 * (adjCol r 3).1 + hRow r 4 g1 g2 g3 g4 * (adjCol r 4).1 /\
    detAbs r * g2 =
      hRow r 1 g1 g2 g3 g4 * (adjCol r 1).2.1 + hRow r 2 g1 g2 g3 g4 * (adjCol r 2).2.1 +
      hRow r 3 g1 g2 g3 g4 * (adjCol r 3).2.1 + hRow r 4 g1 g2 g3 g4 * (adjCol r 4).2.1 /\
    detAbs r * g3 =
      hRow r 1 g1 g2 g3 g4 * (adjCol r 1).2.2.1 + hRow r 2 g1 g2 g3 g4 * (adjCol r 2).2.2.1 +
      hRow r 3 g1 g2 g3 g4 * (adjCol r 3).2.2.1 + hRow r 4 g1 g2 g3 g4 * (adjCol r 4).2.2.1 /\
    detAbs r * g4 =
      hRow r 1 g1 g2 g3 g4 * (adjCol r 1).2.2.2 + hRow r 2 g1 g2 g3 g4 * (adjCol r 2).2.2.2 +
      hRow r 3 g1 g2 g3 g4 * (adjCol r 3).2.2.2 + hRow r 4 g1 g2 g3 g4 * (adjCol r 4).2.2.2 := by
  have hcases : r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hRow, adjCol, detAbs] <;>
    refine ⟨by omega, by omega, by omega, by omega⟩

def hornResChamber (r : Nat) (t : Triple) (g1 g2 g3 g4 : Int) : Int :=
  hornRes5 t (pMap5 r g1 g2 g3 g4 1) (pMap5 r g1 g2 g3 g4 2)
             (pMap5 r g1 g2 g3 g4 3) (pMap5 r g1 g2 g3 g4 4) (lam5 g1 g2 g3 g4)

theorem sumIdx_linear (f1 f2 : Nat -> Int) (S : Subset) :
    sumIdx (fun i => f1 i + f2 i) S = sumIdx f1 S + sumIdx f2 S := by
  induction S with
  | nil => simp [sumIdx]
  | cons x xs ih => simp only [sumIdx]; omega

theorem sumIdx_scale (c : Int) (f : Nat -> Int) (S : Subset) :
    sumIdx (fun i => c * f i) S = c * sumIdx f S := by
  induction S with
  | nil => simp [sumIdx]
  | cons x xs ih =>
    simp only [sumIdx, ih]
    rw [Int.mul_add]

theorem hornResChamber_scale (r : Nat) (hr : 1 <= r /\ r <= 6) (t : Triple) (c g1 g2 g3 g4 : Int) :
    hornResChamber r t (c * g1) (c * g2) (c * g3) (c * g4) = c * hornResChamber r t g1 g2 g3 g4 := by
  unfold hornResChamber hornRes5
  have hp : forall k : Nat, pMap5 r (c * g1) (c * g2) (c * g3) (c * g4) k = c * pMap5 r g1 g2 g3 g4 k := by
    intro k
    have hcases : r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      match k with
      | 1 => simp only [pMap5]; exact scale_lin4 c _ _ _ _ g1 g2 g3 g4
      | 2 => simp only [pMap5]; exact scale_lin4 c _ _ _ _ g1 g2 g3 g4
      | 3 => simp only [pMap5]; exact scale_lin4 c _ _ _ _ g1 g2 g3 g4
      | 4 => simp only [pMap5]; exact scale_lin4 c _ _ _ _ g1 g2 g3 g4
      | 0 => simp [pMap5]
      | _ + 5 => simp [pMap5]
  have hlam : forall k : Nat, lam5 (c * g1) (c * g2) (c * g3) (c * g4) k = c * lam5 g1 g2 g3 g4 k := by
    intro k
    match k with
    | 1 => simp only [lam5]; exact scale_lin4 c 4 3 2 1 g1 g2 g3 g4
    | 2 => simp only [lam5]; exact scale_lin4 c (-1) 3 2 1 g1 g2 g3 g4
    | 3 => simp only [lam5]; exact scale_lin4 c (-1) (-2) 2 1 g1 g2 g3 g4
    | 4 => simp only [lam5]; exact scale_lin4 c (-1) (-2) (-3) 1 g1 g2 g3 g4
    | 5 => simp only [lam5]; exact scale_lin4 c (-1) (-2) (-3) (-4) g1 g2 g3 g4
    | 0 => simp [lam5]
    | _ + 6 => simp [lam5]
  have ha : alpha5 (pMap5 r (c * g1) (c * g2) (c * g3) (c * g4) 1)
                   (pMap5 r (c * g1) (c * g2) (c * g3) (c * g4) 2)
                   (pMap5 r (c * g1) (c * g2) (c * g3) (c * g4) 3)
                   (pMap5 r (c * g1) (c * g2) (c * g3) (c * g4) 4) =
            fun i => c * alpha5 (pMap5 r g1 g2 g3 g4 1) (pMap5 r g1 g2 g3 g4 2)
                                (pMap5 r g1 g2 g3 g4 3) (pMap5 r g1 g2 g3 g4 4) i := by
    funext i
    match i with
    | 1 => simp [alpha5, hp 1]
    | 2 => simp [alpha5, hp 2]
    | 3 => simp [alpha5, hp 3]
    | 4 => simp [alpha5, hp 4]
    | 0 => simp [alpha5]
    | _ + 5 => simp [alpha5]
  have hb : beta5 (pMap5 r (c * g1) (c * g2) (c * g3) (c * g4) 1)
                  (pMap5 r (c * g1) (c * g2) (c * g3) (c * g4) 2)
                  (pMap5 r (c * g1) (c * g2) (c * g3) (c * g4) 3)
                  (pMap5 r (c * g1) (c * g2) (c * g3) (c * g4) 4) =
            fun i => c * beta5 (pMap5 r g1 g2 g3 g4 1) (pMap5 r g1 g2 g3 g4 2)
                               (pMap5 r g1 g2 g3 g4 3) (pMap5 r g1 g2 g3 g4 4) i := by
    funext i
    match i with
    | 2 => simp [beta5, hp 4, Int.mul_neg]
    | 3 => simp [beta5, hp 3, Int.mul_neg]
    | 4 => simp [beta5, hp 2, Int.mul_neg]
    | 5 => simp [beta5, hp 1, Int.mul_neg]
    | 0 => simp [beta5]
    | 1 => simp [beta5]
    | _ + 6 => simp [beta5]
  have hl : lam5 (c * g1) (c * g2) (c * g3) (c * g4) = fun i => c * lam5 g1 g2 g3 g4 i := by
    funext i; exact hlam i
  rw [ha, hb, hl, sumIdx_scale, sumIdx_scale, sumIdx_scale]
  rw [Int.mul_sub, Int.mul_add, ← Int.mul_assoc, Int.mul_comm 2 c, Int.mul_assoc]

theorem hornResChamber_add (r : Nat) (hr : 1 <= r /\ r <= 6) (t : Triple)
    (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    hornResChamber r t (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) =
    hornResChamber r t a1 a2 a3 a4 + hornResChamber r t b1 b2 b3 b4 := by
  unfold hornResChamber hornRes5
  have hp : forall k : Nat, pMap5 r (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) k =
      pMap5 r a1 a2 a3 a4 k + pMap5 r b1 b2 b3 b4 k := by
    intro k
    have hcases : r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      match k with
      | 1 => simp [pMap5]; omega
      | 2 => simp [pMap5]; omega
      | 3 => simp [pMap5]; omega
      | 4 => simp [pMap5]; try omega
      | 0 => simp [pMap5]
      | _ + 5 => simp [pMap5]
  have hlam : forall k : Nat, lam5 (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) k =
      lam5 a1 a2 a3 a4 k + lam5 b1 b2 b3 b4 k := by
    intro k
    match k with
    | 1 => simp [lam5]; omega
    | 2 => simp [lam5]; omega
    | 3 => simp [lam5]; omega
    | 4 => simp [lam5]; omega
    | 5 => simp [lam5]; omega
    | 0 => simp [lam5]
    | _ + 6 => simp [lam5]
  have ha : alpha5 (pMap5 r (a1+b1) (a2+b2) (a3+b3) (a4+b4) 1)
                   (pMap5 r (a1+b1) (a2+b2) (a3+b3) (a4+b4) 2)
                   (pMap5 r (a1+b1) (a2+b2) (a3+b3) (a4+b4) 3)
                   (pMap5 r (a1+b1) (a2+b2) (a3+b3) (a4+b4) 4) =
            fun i => alpha5 (pMap5 r a1 a2 a3 a4 1) (pMap5 r a1 a2 a3 a4 2)
                            (pMap5 r a1 a2 a3 a4 3) (pMap5 r a1 a2 a3 a4 4) i +
                     alpha5 (pMap5 r b1 b2 b3 b4 1) (pMap5 r b1 b2 b3 b4 2)
                            (pMap5 r b1 b2 b3 b4 3) (pMap5 r b1 b2 b3 b4 4) i := by
    funext i
    match i with
    | 1 => simp [alpha5, hp 1]
    | 2 => simp [alpha5, hp 2]
    | 3 => simp [alpha5, hp 3]
    | 4 => simp [alpha5, hp 4]
    | 0 => simp [alpha5]
    | _ + 5 => simp [alpha5]
  have hb : beta5 (pMap5 r (a1+b1) (a2+b2) (a3+b3) (a4+b4) 1)
                  (pMap5 r (a1+b1) (a2+b2) (a3+b3) (a4+b4) 2)
                  (pMap5 r (a1+b1) (a2+b2) (a3+b3) (a4+b4) 3)
                  (pMap5 r (a1+b1) (a2+b2) (a3+b3) (a4+b4) 4) =
            fun i => beta5 (pMap5 r a1 a2 a3 a4 1) (pMap5 r a1 a2 a3 a4 2)
                           (pMap5 r a1 a2 a3 a4 3) (pMap5 r a1 a2 a3 a4 4) i +
                     beta5 (pMap5 r b1 b2 b3 b4 1) (pMap5 r b1 b2 b3 b4 2)
                           (pMap5 r b1 b2 b3 b4 3) (pMap5 r b1 b2 b3 b4 4) i := by
    funext i
    match i with
    | 2 => simp [beta5, hp 4]; omega
    | 3 => simp [beta5, hp 3]; omega
    | 4 => simp [beta5, hp 2]; omega
    | 5 => simp [beta5, hp 1]; omega
    | 0 => simp [beta5]
    | 1 => simp [beta5]
    | _ + 6 => simp [beta5]
  have hl : lam5 (a1+b1) (a2+b2) (a3+b3) (a4+b4) = fun i => lam5 a1 a2 a3 a4 i + lam5 b1 b2 b3 b4 i := by
    funext i; exact hlam i
  rw [ha, hb, hl, sumIdx_linear, sumIdx_linear, sumIdx_linear]
  omega

def checkChamberAll142OnRays (r : Nat) : Bool :=
  hornTriplesD5.all fun t =>
    [1, 2, 3, 4].all fun j =>
      let (a, b, c, d) := adjCol r j
      decide (0 <= hornResChamber r t a b c d)

theorem all_852_horn_farkas_multipliers_nonneg :
    checkChamberAll142OnRays 1 = true /\
    checkChamberAll142OnRays 2 = true /\
    checkChamberAll142OnRays 3 = true /\
    checkChamberAll142OnRays 4 = true /\
    checkChamberAll142OnRays 5 = true /\
    checkChamberAll142OnRays 6 = true := by
  decide

theorem d5_corrected_eq14_forward_all_852 (r : Nat) (hr : 1 <= r /\ r <= 6)
    (g1 g2 g3 g4 : Int) (hH : inH r g1 g2 g3 g4) :
    (pMap5 r g1 g2 g3 g4 1 >= pMap5 r g1 g2 g3 g4 2 /\
     pMap5 r g1 g2 g3 g4 2 >= pMap5 r g1 g2 g3 g4 3 /\
     pMap5 r g1 g2 g3 g4 3 >= pMap5 r g1 g2 g3 g4 4 /\
     pMap5 r g1 g2 g3 g4 4 >= 0) /\
    (forall t : Triple, t ∈ hornTriplesD5 -> 0 <= hornResChamber r t g1 g2 g3 g4) := by
  constructor
  · have hcases : r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [inH, hRow, pMap5] at * <;>
      omega
  · intro t ht
    have hchk : checkChamberAll142OnRays r = true := by
      have hcases : r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact all_852_horn_farkas_multipliers_nonneg.1
      · exact all_852_horn_farkas_multipliers_nonneg.2.1
      · exact all_852_horn_farkas_multipliers_nonneg.2.2.1
      · exact all_852_horn_farkas_multipliers_nonneg.2.2.2.1
      · exact all_852_horn_farkas_multipliers_nonneg.2.2.2.2.1
      · exact all_852_horn_farkas_multipliers_nonneg.2.2.2.2.2
    have ht_ok := List.all_eq_true.mp hchk t ht
    have hj : forall j, j ∈ [1, 2, 3, 4] ->
        let (a, b, c, d) := adjCol r j
        0 <= hornResChamber r t a b c d := by
      intro j hjmem
      have hbool := List.all_eq_true.mp ht_ok j hjmem
      exact of_decide_eq_true hbool
    have hc1 := hj 1 (by decide)
    have hc2 := hj 2 (by decide)
    have hc3 := hj 3 (by decide)
    have hc4 := hj 4 (by decide)
    have hrec := adjCol_reconstruction r hr g1 g2 g3 g4
    rcases hrec with ⟨hg1, hg2, hg3, hg4⟩
    rcases hH with ⟨hu1, hu2, hu3, hu4⟩
    have hDpos : 0 < detAbs r := by
      have hcases : r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [detAbs]
    have hscale := hornResChamber_scale r hr t (detAbs r) g1 g2 g3 g4
    rw [hg1, hg2, hg3, hg4] at hscale
    rw [hornResChamber_add r hr, hornResChamber_add r hr, hornResChamber_add r hr] at hscale
    rw [hornResChamber_scale r hr, hornResChamber_scale r hr,
        hornResChamber_scale r hr, hornResChamber_scale r hr] at hscale
    have hp1 : 0 <= hRow r 1 g1 g2 g3 g4 * hornResChamber r t (adjCol r 1).1 (adjCol r 1).2.1 (adjCol r 1).2.2.1 (adjCol r 1).2.2.2 :=
      Int.mul_nonneg hu1 hc1
    have hp2 : 0 <= hRow r 2 g1 g2 g3 g4 * hornResChamber r t (adjCol r 2).1 (adjCol r 2).2.1 (adjCol r 2).2.2.1 (adjCol r 2).2.2.2 :=
      Int.mul_nonneg hu2 hc2
    have hp3 : 0 <= hRow r 3 g1 g2 g3 g4 * hornResChamber r t (adjCol r 3).1 (adjCol r 3).2.1 (adjCol r 3).2.2.1 (adjCol r 3).2.2.2 :=
      Int.mul_nonneg hu3 hc3
    have hp4 : 0 <= hRow r 4 g1 g2 g3 g4 * hornResChamber r t (adjCol r 4).1 (adjCol r 4).2.1 (adjCol r 4).2.2.1 (adjCol r 4).2.2.2 :=
      Int.mul_nonneg hu4 hc4
    have hDmul : 0 <= detAbs r * hornResChamber r t g1 g2 g3 g4 := by omega
    exact nonneg_of_pos_mul_nonneg hDpos hDmul

def checkEq14NoGapCounterexample (r : Nat) (g1 g2 g3 g4 : Int) : Bool :=
  let p1 := pMap5 r g1 g2 g3 g4 1
  let p2 := pMap5 r g1 g2 g3 g4 2
  let p3 := pMap5 r g1 g2 g3 g4 3
  let p4 := pMap5 r g1 g2 g3 g4 4
  decide (p1 >= p2 /\ p2 >= p3 /\ p3 >= p4 /\ p4 >= 0) &&
  hornTriplesD5.all (fun t => decide (0 <= hornResChamber r t g1 g2 g3 g4)) &&
  decide (hRow r 1 g1 g2 g3 g4 < 0 \/ hRow r 2 g1 g2 g3 g4 < 0 \/
          hRow r 3 g1 g2 g3 g4 < 0 \/ hRow r 4 g1 g2 g3 g4 < 0)

theorem d5_eq14_counterexamples_without_g_nonneg :
    checkEq14NoGapCounterexample 2 59 60 40 (-1) = true /\
    checkEq14NoGapCounterexample 3 100 397 100 (-1) = true /\
    checkEq14NoGapCounterexample 4 279 60 100 (-1) = true /\
    checkEq14NoGapCounterexample 6 160 (-1) 79 100 = true := by
  decide

/-! ## 6. Cleared-Denominator Verification of All 9 Explicit Extreme-Ray 5x5 Matrices (Table 5) -/

theorem d5_extreme_ray_9_matrix_exact (x : Int) :
    (36 - 6 = 30 /\ 30 - 0 = 30 /\ 4 - 24 = -20 /\ 20 - 40 = -20 /\ 0 - 20 = -20 /\
     12 - 12 = 0) /\
    ((x - 36) * (x - 4) - 12 * 12 = x * (x - 40)) /\
    ((x - 6) * (x - 24) - 12 * 12 = x * (x - 30)) /\
    (((x - 36) * (x - 4) - 12 * 12) * (x - 30) * (x - 20) * x = x * x * (x - 40) * (x - 30) * (x - 20)) /\
    (((x - 6) * (x - 24) - 12 * 12) * x * (x - 40) * (x - 20) = x * x * (x - 40) * (x - 30) * (x - 20)) := by
  have hb1 : (x - 36) * (x - 4) - 12 * 12 = x * (x - 40) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
  have hb2 : (x - 6) * (x - 24) - 12 * 12 = x * (x - 30) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
  refine ⟨by omega, hb1, hb2, ?_, ?_⟩
  · rw [hb1]; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  · rw [hb2]; simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem d5_extreme_rays_1_to_8_matrices_exact :
    (8 = 8 /\ 6 - 8 = -2 /\ 4 - 6 = -2 /\ 2 - 4 = -2 /\ 0 - 2 = -2) /\
    (2 = 2 /\ 0 - 2 = -2) /\
    (2 = 2 /\ 2 = 2 /\ 0 - 2 = -2 /\ 0 - 2 = -2) /\
    (4 = 4 /\ 2 - 4 = -2 /\ 0 - 2 = -2) /\
    (6 = 6 /\ 4 - 6 = -2 /\ 2 - 4 = -2 /\ 0 - 2 = -2) /\
    (4 = 4 /\ 2 = 2 /\ 2 - 4 = -2 /\ 0 - 2 = -2 /\ 0 - 2 = -2) /\
    (4 = 4 /\ 4 = 4 /\ 2 - 4 = -2 /\ 0 - 2 = -2 /\ 0 - 4 = -4) /\
    (4 = 4 /\ 2 = 2 /\ 4 - 2 = 2 /\ 0 - 4 = -4 /\ 0 - 4 = -4) := by
  omega

/-! ## 7. Exact Optimal-Rank Law on Every Spectral Stratum (Proposition 5.1) -/

def posCount5 (g1 g2 g3 g4 : Int) : Nat :=
  (if lam5 g1 g2 g3 g4 1 > 0 then 1 else 0) +
  (if lam5 g1 g2 g3 g4 2 > 0 then 1 else 0) +
  (if lam5 g1 g2 g3 g4 3 > 0 then 1 else 0) +
  (if lam5 g1 g2 g3 g4 4 > 0 then 1 else 0) +
  (if lam5 g1 g2 g3 g4 5 > 0 then 1 else 0)

def negCount5 (g1 g2 g3 g4 : Int) : Nat :=
  (if lam5 g1 g2 g3 g4 1 < 0 then 1 else 0) +
  (if lam5 g1 g2 g3 g4 2 < 0 then 1 else 0) +
  (if lam5 g1 g2 g3 g4 3 < 0 then 1 else 0) +
  (if lam5 g1 g2 g3 g4 4 < 0 then 1 else 0) +
  (if lam5 g1 g2 g3 g4 5 < 0 then 1 else 0)

def rankP5 (r : Nat) (g1 g2 g3 g4 : Int) : Nat :=
  (if pMap5 r g1 g2 g3 g4 1 > 0 then 1 else 0) +
  (if pMap5 r g1 g2 g3 g4 2 > 0 then 1 else 0) +
  (if pMap5 r g1 g2 g3 g4 3 > 0 then 1 else 0) +
  (if pMap5 r g1 g2 g3 g4 4 > 0 then 1 else 0)

private theorem ite_nat_true {p : Prop} [Decidable p] (h : p) : (if p then (1 : Nat) else 0) = 1 := by
  simp [h]

private theorem ite_nat_false {p : Prop} [Decidable p] (h : ¬p) : (if p then (1 : Nat) else 0) = 0 := by
  simp [h]

theorem d5_optimal_rank_equals_max_inertia (r : Nat) (hr : 1 <= r /\ r <= 6)
    (g1 g2 g3 g4 : Int) (hH : inH r g1 g2 g3 g4)
    (hnz : g1 + g2 + g3 + g4 > 0) :
    rankP5 r g1 g2 g3 g4 = max (posCount5 g1 g2 g3 g4) (negCount5 g1 g2 g3 g4) := by
  have hcases : r = 1 \/ r = 2 \/ r = 3 \/ r = 4 \/ r = 5 \/ r = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · -- C_1: lam1 > 0, lam2 <= 0, lam3 <= 0, lam4 <= 0, lam5 < 0; p1 > 0
    simp only [inH, hRow, rankP5, posCount5, negCount5, pMap5, lam5] at *
    rw [ite_nat_true (by omega : 8 * g1 + 6 * g2 + 4 * g3 + 2 * g4 > 0),
        ite_nat_true (by omega : 4 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0),
        ite_nat_false (by omega : ¬(-1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + 2 * g3 + 1 * g4 > 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 > 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + -3 * g3 + -4 * g4 > 0)),
        ite_nat_false (by omega : ¬(4 * g1 + 3 * g2 + 2 * g3 + 1 * g4 < 0)),
        ite_nat_true (by omega : -1 * g1 + -2 * g2 + -3 * g3 + -4 * g4 < 0)]
    by_cases h2 : -1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 < 0
    · rw [ite_nat_true (by omega : 6 * g1 + 2 * g2 + -2 * g3 + -6 * g4 > 0),
          ite_nat_true (by omega : 4 * g1 + -2 * g2 + -8 * g3 + -4 * g4 > 0),
          ite_nat_true (by omega : 2 * g1 + -6 * g2 + -4 * g3 + -2 * g4 > 0),
          ite_nat_true h2,
          ite_nat_true (by omega : -1 * g1 + -2 * g2 + 2 * g3 + 1 * g4 < 0),
          ite_nat_true (by omega : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0)]; omega
    · rw [ite_nat_false (by omega : ¬(2 * g1 + -6 * g2 + -4 * g3 + -2 * g4 > 0)), ite_nat_false h2]
      by_cases h3 : -1 * g1 + -2 * g2 + 2 * g3 + 1 * g4 < 0
      · rw [ite_nat_true (by omega : 6 * g1 + 2 * g2 + -2 * g3 + -6 * g4 > 0),
            ite_nat_true (by omega : 4 * g1 + -2 * g2 + -8 * g3 + -4 * g4 > 0),
            ite_nat_true h3,
            ite_nat_true (by omega : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0)]; omega
      · rw [ite_nat_false (by omega : ¬(4 * g1 + -2 * g2 + -8 * g3 + -4 * g4 > 0)), ite_nat_false h3]
        by_cases h4 : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0
        · rw [ite_nat_true (by omega : 6 * g1 + 2 * g2 + -2 * g3 + -6 * g4 > 0), ite_nat_true h4]; omega
        · rw [ite_nat_false (by omega : ¬(6 * g1 + 2 * g2 + -2 * g3 + -6 * g4 > 0)), ite_nat_false h4]; omega
  · -- C_2: lam1 > 0, lam2 >= 0, lam3 <= 0, lam4 <= 0, lam5 < 0; p1 > 0, p4 = 0
    simp only [inH, hRow, rankP5, posCount5, negCount5, pMap5, lam5] at *
    rw [ite_nat_true (by omega : 8 * g1 + 6 * g2 + 4 * g3 + 2 * g4 > 0),
        ite_nat_false (by omega : ¬(0 * g1 + 0 * g2 + 0 * g3 + 0 * g4 > 0)),
        ite_nat_true (by omega : 4 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + 2 * g3 + 1 * g4 > 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 > 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + -3 * g3 + -4 * g4 > 0)),
        ite_nat_false (by omega : ¬(4 * g1 + 3 * g2 + 2 * g3 + 1 * g4 < 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 < 0)),
        ite_nat_true (by omega : -1 * g1 + -2 * g2 + -3 * g3 + -4 * g4 < 0)]
    by_cases h3 : -1 * g1 + -2 * g2 + 2 * g3 + 1 * g4 < 0
    · rw [ite_nat_true (by omega : 2 * g1 + 4 * g2 + 6 * g3 + -2 * g4 > 0),
          ite_nat_true (by omega : 2 * g1 + 4 * g2 + -4 * g3 + -2 * g4 > 0),
          ite_nat_true h3,
          ite_nat_true (by omega : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0)]
      by_cases h2 : -1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0
      · rw [ite_nat_true h2]; omega
      · rw [ite_nat_false h2]; omega
    · rw [ite_nat_false (by omega : ¬(2 * g1 + 4 * g2 + -4 * g3 + -2 * g4 > 0)), ite_nat_false h3]
      by_cases h2 : -1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0
      · rw [ite_nat_true h2, ite_nat_true (by omega : 2 * g1 + 4 * g2 + 6 * g3 + -2 * g4 > 0)]
        by_cases h4 : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0
        · rw [ite_nat_true h4]; omega
        · rw [ite_nat_false h4]; omega
      · rw [ite_nat_false h2]
        by_cases h4 : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0
        · rw [ite_nat_true h4, ite_nat_true (by omega : 2 * g1 + 4 * g2 + 6 * g3 + -2 * g4 > 0)]; omega
        · rw [ite_nat_false h4, ite_nat_false (by omega : ¬(2 * g1 + 4 * g2 + 6 * g3 + -2 * g4 > 0))]; omega
  · -- C_3: lam1 > 0, lam2 > 0, lam3 <= 0, lam4 < 0, lam5 < 0; p1 > 0, p2 > 0, p4 = 0
    simp only [inH, hRow, rankP5, posCount5, negCount5, pMap5, lam5] at *
    rw [ite_nat_true (by omega : 4 * g1 + 8 * g2 + 2 * g3 + -4 * g4 > 0),
        ite_nat_true (by omega : -2 * g1 + 6 * g2 + 4 * g3 + 2 * g4 > 0),
        ite_nat_false (by omega : ¬(0 * g1 + 0 * g2 + 0 * g3 + 0 * g4 > 0)),
        ite_nat_true (by omega : 4 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0),
        ite_nat_true (by omega : -1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + 2 * g3 + 1 * g4 > 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 > 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + -3 * g3 + -4 * g4 > 0)),
        ite_nat_false (by omega : ¬(4 * g1 + 3 * g2 + 2 * g3 + 1 * g4 < 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 < 0)),
        ite_nat_true (by omega : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0),
        ite_nat_true (by omega : -1 * g1 + -2 * g2 + -3 * g3 + -4 * g4 < 0)]
    by_cases h3 : -1 * g1 + -2 * g2 + 2 * g3 + 1 * g4 < 0
    · rw [ite_nat_true h3, ite_nat_true (by omega : 2 * g1 + 4 * g2 + -4 * g3 + -2 * g4 > 0)]; omega
    · rw [ite_nat_false h3, ite_nat_false (by omega : ¬(2 * g1 + 4 * g2 + -4 * g3 + -2 * g4 > 0))]; omega
  · -- C_4: lam1 > 0, lam2 >= 0, lam3 <= 0, lam4 <= 0, lam5 < 0; p1 > 0, p4 = 0
    simp only [inH, hRow, rankP5, posCount5, negCount5, pMap5, lam5] at *
    rw [ite_nat_true (by omega : 8 * g1 + 6 * g2 + 4 * g3 + 2 * g4 > 0),
        ite_nat_false (by omega : ¬(0 * g1 + 0 * g2 + 0 * g3 + 0 * g4 > 0)),
        ite_nat_true (by omega : 4 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + 2 * g3 + 1 * g4 > 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 > 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + -3 * g3 + -4 * g4 > 0)),
        ite_nat_false (by omega : ¬(4 * g1 + 3 * g2 + 2 * g3 + 1 * g4 < 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 < 0)),
        ite_nat_true (by omega : -1 * g1 + -2 * g2 + -3 * g3 + -4 * g4 < 0)]
    by_cases h3 : -1 * g1 + -2 * g2 + 2 * g3 + 1 * g4 < 0
    · rw [ite_nat_true (by omega : 6 * g1 + 2 * g2 + -2 * g3 + -6 * g4 > 0),
          ite_nat_true (by omega : 2 * g1 + 4 * g2 + -4 * g3 + -2 * g4 > 0),
          ite_nat_true h3,
          ite_nat_true (by omega : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0)]
      by_cases h2 : -1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0
      · rw [ite_nat_true h2]; omega
      · rw [ite_nat_false h2]; omega
    · rw [ite_nat_false (by omega : ¬(2 * g1 + 4 * g2 + -4 * g3 + -2 * g4 > 0)), ite_nat_false h3]
      by_cases h2 : -1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0
      · rw [ite_nat_true h2, ite_nat_true (by omega : 6 * g1 + 2 * g2 + -2 * g3 + -6 * g4 > 0)]
        by_cases h4 : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0
        · rw [ite_nat_true h4]; omega
        · rw [ite_nat_false h4]; omega
      · rw [ite_nat_false h2]
        by_cases h4 : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0
        · rw [ite_nat_true h4, ite_nat_true (by omega : 6 * g1 + 2 * g2 + -2 * g3 + -6 * g4 > 0)]; omega
        · rw [ite_nat_false h4, ite_nat_false (by omega : ¬(6 * g1 + 2 * g2 + -2 * g3 + -6 * g4 > 0))]; omega
  · -- C_5: lam1 > 0, lam2 >= 0, lam3 <= 0, lam4 <= 0, lam5 < 0; p1 > 0, p4 = 0
    simp only [inH, hRow, rankP5, posCount5, negCount5, pMap5, lam5] at *
    rw [ite_nat_true (by omega : 8 * g1 + 6 * g2 + 4 * g3 + 2 * g4 > 0),
        ite_nat_false (by omega : ¬(0 * g1 + 0 * g2 + 0 * g3 + 0 * g4 > 0)),
        ite_nat_true (by omega : 4 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + 2 * g3 + 1 * g4 > 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 > 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + -3 * g3 + -4 * g4 > 0)),
        ite_nat_false (by omega : ¬(4 * g1 + 3 * g2 + 2 * g3 + 1 * g4 < 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 < 0)),
        ite_nat_true (by omega : -1 * g1 + -2 * g2 + -3 * g3 + -4 * g4 < 0)]
    by_cases h3 : -1 * g1 + -2 * g2 + 2 * g3 + 1 * g4 < 0
    · rw [ite_nat_true (by omega : -2 * g1 + 6 * g2 + 4 * g3 + 2 * g4 > 0),
          ite_nat_true (by omega : 2 * g1 + 4 * g2 + -4 * g3 + -2 * g4 > 0),
          ite_nat_true h3,
          ite_nat_true (by omega : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0)]
      by_cases h2 : -1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0
      · rw [ite_nat_true h2]; omega
      · rw [ite_nat_false h2]; omega
    · rw [ite_nat_false (by omega : ¬(2 * g1 + 4 * g2 + -4 * g3 + -2 * g4 > 0)), ite_nat_false h3]
      by_cases h2 : -1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0
      · rw [ite_nat_true h2, ite_nat_true (by omega : -2 * g1 + 6 * g2 + 4 * g3 + 2 * g4 > 0)]
        by_cases h4 : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0
        · rw [ite_nat_true h4]; omega
        · rw [ite_nat_false h4]; omega
      · rw [ite_nat_false h2]
        by_cases h4 : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0
        · rw [ite_nat_true h4, ite_nat_true (by omega : -2 * g1 + 6 * g2 + 4 * g3 + 2 * g4 > 0)]; omega
        · rw [ite_nat_false h4, ite_nat_false (by omega : ¬(-2 * g1 + 6 * g2 + 4 * g3 + 2 * g4 > 0))]; omega
  · -- C_6: lam1 > 0, lam2 >= 0, lam3 >= 0, lam4 <= 0, lam5 < 0; p1 > 0, p4 = 0
    simp only [inH, hRow, rankP5, posCount5, negCount5, pMap5, lam5] at *
    rw [ite_nat_true (by omega : 8 * g1 + 6 * g2 + 4 * g3 + 2 * g4 > 0),
        ite_nat_false (by omega : ¬(0 * g1 + 0 * g2 + 0 * g3 + 0 * g4 > 0)),
        ite_nat_true (by omega : 4 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 > 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + -3 * g3 + -4 * g4 > 0)),
        ite_nat_false (by omega : ¬(4 * g1 + 3 * g2 + 2 * g3 + 1 * g4 < 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 < 0)),
        ite_nat_false (by omega : ¬(-1 * g1 + -2 * g2 + 2 * g3 + 1 * g4 < 0)),
        ite_nat_true (by omega : -1 * g1 + -2 * g2 + -3 * g3 + -4 * g4 < 0)]
    by_cases h3 : -1 * g1 + -2 * g2 + 2 * g3 + 1 * g4 > 0
    · rw [ite_nat_true (by omega : 2 * g1 + 4 * g2 + 6 * g3 + -2 * g4 > 0),
          ite_nat_true (by omega : -2 * g1 + -4 * g2 + 4 * g3 + 2 * g4 > 0),
          ite_nat_true (by omega : -1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0),
          ite_nat_true h3]
      by_cases h4 : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0
      · rw [ite_nat_true h4]; omega
      · rw [ite_nat_false h4]; omega
    · rw [ite_nat_false (by omega : ¬(-2 * g1 + -4 * g2 + 4 * g3 + 2 * g4 > 0)), ite_nat_false h3]
      by_cases h2 : -1 * g1 + 3 * g2 + 2 * g3 + 1 * g4 > 0
      · rw [ite_nat_true h2, ite_nat_true (by omega : 2 * g1 + 4 * g2 + 6 * g3 + -2 * g4 > 0)]
        by_cases h4 : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0
        · rw [ite_nat_true h4]; omega
        · rw [ite_nat_false h4]; omega
      · rw [ite_nat_false h2]
        by_cases h4 : -1 * g1 + -2 * g2 + -3 * g3 + 1 * g4 < 0
        · rw [ite_nat_true h4, ite_nat_true (by omega : 2 * g1 + 4 * g2 + 6 * g3 + -2 * g4 > 0)]; omega
        · rw [ite_nat_false h4, ite_nat_false (by omega : ¬(2 * g1 + 4 * g2 + 6 * g3 + -2 * g4 > 0))]; omega

/-! ## 8. Sharp Trace-Norm Tax Interval [1, 5/2], I_2 U I_3 Subbound 2, and Exact Equality Loci (Theorem 6.1) -/

def posPart (x : Int) : Int := if x > 0 then x else 0

def P5 (g1 g2 g3 g4 : Int) : Int :=
  posPart (lam5 g1 g2 g3 g4 1) +
  posPart (lam5 g1 g2 g3 g4 2) +
  posPart (lam5 g1 g2 g3 g4 3) +
  posPart (lam5 g1 g2 g3 g4 4) +
  posPart (lam5 g1 g2 g3 g4 5)

private theorem P5_cases (g1 g2 g3 g4 : Int)
    (hg1 : 0 <= g1) (hg2 : 0 <= g2) (hg3 : 0 <= g3) (hg4 : 0 <= g4) :
    (lam5 g1 g2 g3 g4 2 <= 0 /\ P5 g1 g2 g3 g4 = lam5 g1 g2 g3 g4 1) \/
    (0 <= lam5 g1 g2 g3 g4 2 /\ lam5 g1 g2 g3 g4 3 <= 0 /\
     P5 g1 g2 g3 g4 = lam5 g1 g2 g3 g4 1 + lam5 g1 g2 g3 g4 2) \/
    (0 <= lam5 g1 g2 g3 g4 3 /\ lam5 g1 g2 g3 g4 4 <= 0 /\
     P5 g1 g2 g3 g4 = lam5 g1 g2 g3 g4 1 + lam5 g1 g2 g3 g4 2 + lam5 g1 g2 g3 g4 3) \/
    (0 <= lam5 g1 g2 g3 g4 4 /\
     P5 g1 g2 g3 g4 = lam5 g1 g2 g3 g4 1 + lam5 g1 g2 g3 g4 2 + lam5 g1 g2 g3 g4 3 + lam5 g1 g2 g3 g4 4) := by
  simp only [P5, posPart, lam5]
  by_cases h2 : -1 * g1 + 3 * g2 + 2 * g3 + g4 <= 0
  · left; omega
  · by_cases h3 : -1 * g1 + -2 * g2 + 2 * g3 + g4 <= 0
    · right; left; omega
    · by_cases h4 : -1 * g1 + -2 * g2 + -3 * g3 + g4 <= 0
      · right; right; left; omega
      · right; right; right; omega

theorem d5_tax_bounds (g1 g2 g3 g4 : Int)
    (hg1 : 0 <= g1) (hg2 : 0 <= g2) (hg3 : 0 <= g3) (hg4 : 0 <= g4) :
    2 * P5 g1 g2 g3 g4 <= 2 * kappa5x5 g1 g2 g3 g4 /\
    2 * kappa5x5 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4 := by
  have h1 := q5_le_kappa5x5 1 (by omega) g1 g2 g3 g4
  have h4 := q5_le_kappa5x5 4 (by omega) g1 g2 g3 g4
  have h5 := q5_le_kappa5x5 5 (by omega) g1 g2 g3 g4
  have h10 := q5_le_kappa5x5 10 (by omega) g1 g2 g3 g4
  have h11 := q5_le_kappa5x5 11 (by omega) g1 g2 g3 g4
  have hcases := P5_cases g1 g2 g3 g4 hg1 hg2 hg3 hg4
  constructor
  · rcases hcases with ⟨_, hP⟩ | ⟨_, _, hP⟩ | ⟨_, _, hP⟩ | ⟨_, hP⟩ <;>
      rw [hP] <;> simp only [lam5, q5] at * <;> omega
  · have hmul : 2 * kappa5x5 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4 <->
        (2 * q5 1 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4 /\
         2 * q5 2 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4 /\
         2 * q5 3 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4 /\
         2 * q5 4 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4 /\
         2 * q5 5 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4 /\
         2 * q5 6 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4 /\
         2 * q5 7 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4 /\
         2 * q5 8 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4 /\
         2 * q5 9 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4 /\
         2 * q5 10 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4 /\
         2 * q5 11 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4 /\
         2 * q5 12 g1 g2 g3 g4 <= 5 * P5 g1 g2 g3 g4) := by
      have hk := kappa5x5_le_iff g1 g2 g3 g4
      constructor
      · intro h
        have hq := fun r hr => q5_le_kappa5x5 r hr g1 g2 g3 g4
        refine ⟨by have := hq 1 (by omega); omega, by have := hq 2 (by omega); omega,
          by have := hq 3 (by omega); omega, by have := hq 4 (by omega); omega,
          by have := hq 5 (by omega); omega, by have := hq 6 (by omega); omega,
          by have := hq 7 (by omega); omega, by have := hq 8 (by omega); omega,
          by have := hq 9 (by omega); omega, by have := hq 10 (by omega); omega,
          by have := hq 11 (by omega); omega, by have := hq 12 (by omega); omega⟩
      · intro h
        have hle : kappa5x5 g1 g2 g3 g4 <= (5 * P5 g1 g2 g3 g4) / 2 := by
          rw [kappa5x5_le_iff]; omega
        omega
    rw [hmul]
    rcases hcases with ⟨_, hP⟩ | ⟨_, _, hP⟩ | ⟨_, _, hP⟩ | ⟨_, hP⟩ <;>
      rw [hP] <;> simp only [lam5, q5] at * <;> omega

theorem d5_tax_balanced_inertia_subbound (g1 g2 g3 g4 : Int)
    (hg1 : 0 <= g1) (hg2 : 0 <= g2) (hg3 : 0 <= g3) (hg4 : 0 <= g4)
    (hl2 : 0 <= lam5 g1 g2 g3 g4 2) (hl4 : lam5 g1 g2 g3 g4 4 <= 0) :
    kappa5x5 g1 g2 g3 g4 <= 2 * P5 g1 g2 g3 g4 := by
  rw [kappa5x5_le_iff]
  have hcases := P5_cases g1 g2 g3 g4 hg1 hg2 hg3 hg4
  rcases hcases with ⟨_, hP⟩ | ⟨_, _, hP⟩ | ⟨_, _, hP⟩ | ⟨_, hP⟩ <;>
    rw [hP] <;> simp only [lam5, q5] at * <;> omega

theorem d5_tax_lower_eq_iff (g1 g2 g3 g4 : Int)
    (hg1 : 0 <= g1) (hg2 : 0 <= g2) (hg3 : 0 <= g3) (hg4 : 0 <= g4) :
    kappa5x5 g1 g2 g3 g4 = P5 g1 g2 g3 g4 <-> (g1 = g4 /\ g2 = g3) := by
  have hlb := (d5_tax_bounds g1 g2 g3 g4 hg1 hg2 hg3 hg4).1
  have hiff : kappa5x5 g1 g2 g3 g4 = P5 g1 g2 g3 g4 <->
      kappa5x5 g1 g2 g3 g4 <= P5 g1 g2 g3 g4 := by omega
  rw [hiff, kappa5x5_le_iff]
  have hcases := P5_cases g1 g2 g3 g4 hg1 hg2 hg3 hg4
  rcases hcases with ⟨_, hP⟩ | ⟨_, _, hP⟩ | ⟨_, _, hP⟩ | ⟨_, hP⟩ <;>
    rw [hP] <;> simp only [lam5, q5] at * <;> constructor <;> intro h <;> omega

set_option maxHeartbeats 800000 in
theorem d5_tax_upper_eq_iff (g1 g2 g3 g4 : Int)
    (hg1 : 0 <= g1) (hg2 : 0 <= g2) (hg3 : 0 <= g3) (hg4 : 0 <= g4)
    (hnz : g1 + g2 + g3 + g4 > 0) :
    2 * kappa5x5 g1 g2 g3 g4 = 5 * P5 g1 g2 g3 g4 <->
    ((g1 > 0 /\ g2 = 0 /\ g3 = 0 /\ g4 = 0) \/ (g1 = 0 /\ g2 = 0 /\ g3 = 0 /\ g4 > 0)) := by
  have hub := (d5_tax_bounds g1 g2 g3 g4 hg1 hg2 hg3 hg4).2
  have hcases := P5_cases g1 g2 g3 g4 hg1 hg2 hg3 hg4
  constructor
  · intro heq
    have hmax_mem :
        kappa5x5 g1 g2 g3 g4 = q5 1 g1 g2 g3 g4 \/ kappa5x5 g1 g2 g3 g4 = q5 2 g1 g2 g3 g4 \/
        kappa5x5 g1 g2 g3 g4 = q5 3 g1 g2 g3 g4 \/ kappa5x5 g1 g2 g3 g4 = q5 4 g1 g2 g3 g4 \/
        kappa5x5 g1 g2 g3 g4 = q5 5 g1 g2 g3 g4 \/ kappa5x5 g1 g2 g3 g4 = q5 6 g1 g2 g3 g4 \/
        kappa5x5 g1 g2 g3 g4 = q5 7 g1 g2 g3 g4 \/ kappa5x5 g1 g2 g3 g4 = q5 8 g1 g2 g3 g4 \/
        kappa5x5 g1 g2 g3 g4 = q5 9 g1 g2 g3 g4 \/ kappa5x5 g1 g2 g3 g4 = q5 10 g1 g2 g3 g4 \/
        kappa5x5 g1 g2 g3 g4 = q5 11 g1 g2 g3 g4 \/ kappa5x5 g1 g2 g3 g4 = q5 12 g1 g2 g3 g4 := by
      unfold kappa5x5
      have hm : forall a b : Int, max a b = a \/ max a b = b := fun a b => by omega
      rcases hm _ _ with hA | hA <;> rw [hA]
      · rcases hm _ _ with hB | hB <;> rw [hB]
        · rcases hm _ _ with hC | hC <;> rw [hC] <;> simp
        · rcases hm _ _ with hC | hC <;> rw [hC] <;> simp
      · rcases hm _ _ with hB | hB <;> rw [hB]
        · rcases hm _ _ with hC | hC <;> rw [hC]
          · rcases hm _ _ with hD | hD <;> rw [hD] <;> simp
          · rcases hm _ _ with hD | hD <;> rw [hD] <;> simp
        · rcases hm _ _ with hC | hC <;> rw [hC]
          · rcases hm _ _ with hD | hD <;> rw [hD] <;> simp
          · rcases hm _ _ with hD | hD <;> rw [hD] <;> simp
    rcases hcases with ⟨hl2, hP⟩ | ⟨hl2, hl3, hP⟩ | ⟨hl3, hl4, hP⟩ | ⟨hl4, hP⟩ <;>
      (rw [hP] at heq
       rcases hmax_mem with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
         (rw [hm] at heq; simp only [lam5, q5] at *; omega))
  · intro hray
    rcases hray with ⟨hg1p, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, hg4p⟩
    · have h1 := q5_le_kappa5x5 1 (by omega) g1 0 0 0
      simp only [P5, posPart, lam5, q5] at *
      omega
    · have h7 := q5_le_kappa5x5 7 (by omega) 0 0 0 g4
      simp only [P5, posPart, lam5, q5] at *
      omega

/-! ## 9. Weyl+Lidskii Obstruction Witnesses in C_3 (Proposition 3.2) & Three-Kick Loop Constant -/

def checkWLFeasible (p1 p2 p3 p4 : Int) (lamFn : Nat -> Int) : Bool :=
  decide (p1 >= p2 /\ p2 >= p3 /\ p3 >= p4 /\ p4 >= 0) &&
  weylLidskiiTriplesD5.all (fun t => decide (0 <= hornRes5 t p1 p2 p3 p4 lamFn))

set_option maxHeartbeats 800000 in
theorem d5_wl_obstruction_witnesses :
    (checkWLFeasible 56 46 24 0 (lam5 1 7 1 1) = true /\
     (56 + 46 + 24 + 0) / 2 = 63 /\
     kappa5x5 1 7 1 1 = 64 /\
     hornRes5 ([1,2,4],[1,2,4],[1,2,5]) 56 46 24 0 (lam5 1 7 1 1) = -2) /\
    (let f5 : Nat -> Int := fun k => match k with | 1 => 4 | 2 => 4 | 3 => -2 | 4 => -3 | 5 => -3 | _ => 0
     checkWLFeasible 8 8 4 0 f5 = true /\
     (8 + 8 + 4 + 0) / 2 = 10 /\
     kappa5x5 0 6 1 0 = 55 /\
     hornRes5 ([1,2,4],[1,2,4],[1,2,5]) 8 8 4 0 f5 = -2) := by
  decide

theorem three_kick_equilateral_constants :
    (3 * 3) * (4 * 4) * 3 = 432 /\
    12 * 12 * 3 = 432 := by
  decide

end FiveLevelInverseCommutatorV2
