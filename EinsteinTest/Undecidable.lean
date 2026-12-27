import Mathlib.Computability.Halting

/- A uniform reduction in the presentation consisting of Robinson arithmetic
and a c.e. list of nullary facts. Each observation in the lower bound is a
nullary atom. A stage predicate indexes the facts that have a finite witness. -/
namespace EinsteinTest.Recognition

structure Arithmetic (M : Type) where
  zero : M
  succ : M → M
  add : M → M → M
  mul : M → M → M
  ne : ∀ x, succ x ≠ zero
  inj : ∀ x y, succ x = succ y → x = y
  pred : ∀ x, x = zero ∨ ∃ y, x = succ y
  az : ∀ x, add x zero = x
  asu : ∀ x y, add x (succ y) = succ (add x y)
  mz : ∀ x, mul x zero = zero
  msu : ∀ x y, mul x (succ y) = add (mul x y) x

def standard : Arithmetic ℕ where
  zero := 0
  succ := Nat.succ
  add := Nat.add
  mul := Nat.mul
  ne := Nat.succ_ne_zero
  inj _ _ := Nat.succ.inj
  pred x := by cases x with
              | zero => exact Or.inl rfl
              | succ y => exact Or.inr ⟨y,rfl⟩
  az := Nat.add_zero
  asu := Nat.add_succ
  mz := Nat.mul_zero
  msu := Nat.mul_succ

abbrev Stages := ℕ → ℕ → Prop
def facts (A : Stages) : Set ℕ := {n | ∃ t, A n t}
def entails (A : Stages) (n : ℕ) : Prop :=
  ∀ (M : Type) (_ : Arithmetic M) (marks : Set ℕ), facts A ⊆ marks → n ∈ marks

theorem atom_iff (A : Stages) (n : ℕ) : entails A n ↔ ∃ t, A n t :=
  ⟨fun h => h ℕ standard (facts A) (Set.Subset.refl _), fun h _ _ _ hsub => hsub h⟩

def predictions (A : Stages) : Set ℕ := {n | entails A n}
def Dist (A B : Stages) : Prop := predictions A ≠ predictions B
def Candidate (A B : Stages) (D : Set ℕ) : Prop :=
  D ⊆ predictions A ∩ predictions B ∧ (predictions B \ predictions A).Nonempty

theorem candidate_iff (A B : Stages) :
    Candidate A B ∅ ↔ ∃ n t, B n t ∧ ∀ u, ¬ A n u := by
  constructor
  · rintro ⟨_,n,hb,ha⟩
    obtain ⟨t,ht⟩ := (atom_iff B n).1 hb
    exact ⟨n,t,ht,fun u hu => ha ((atom_iff A n).2 ⟨u,hu⟩)⟩
  · rintro ⟨n,t,ht,hno⟩
    exact ⟨Set.empty_subset _,n,(atom_iff B n).2 ⟨t,ht⟩,
      fun ha => (atom_iff A n).1 ha |>.elim fun u hu => hno u hu⟩

theorem dist_iff (A B : Stages) :
    Dist A B ↔ Candidate A B ∅ ∨ Candidate B A ∅ := by
  classical
  constructor
  · intro h
    by_contra! hn
    apply h
    ext n
    constructor
    · intro hA
      by_contra hB
      exact hn.2 ⟨Set.empty_subset _,n,hA,hB⟩
    · intro hB
      by_contra hA
      exact hn.1 ⟨Set.empty_subset _,n,hB,hA⟩
  · rintro (⟨_,n,hb,ha⟩|⟨_,n,ha,hb⟩) he
    · exact ha (he.symm ▸ hb)
    · exact hb (he ▸ ha)

def allFacts : Stages := fun _ _ => True
def counterexampleStages (R : ℕ × ℕ × ℕ → Bool) (x : ℕ) : Stages :=
  fun n t => R (x,n,t) = false

theorem omit_computable (R : ℕ × ℕ × ℕ → Bool) (hc : Computable R) :
    Computable (fun p : ℕ × ℕ × ℕ => !R p) := by
  exact
    (Computable.cond hc (Computable.const false) (Computable.const true)).of_eq
      (g := fun p => !R p) (fun p => by dsimp; cases R p <;> rfl)

theorem two_quantifiers (R : ℕ × ℕ × ℕ → Bool) (x : ℕ) :
    (Dist (counterexampleStages R x) allFacts ↔ ∃ n, ∀ t, R (x,n,t) = true) ∧
    (Candidate (counterexampleStages R x) allFacts ∅ ↔ ∃ n, ∀ t, R (x,n,t) = true) := by
  have hc : Candidate (counterexampleStages R x) allFacts ∅ ↔ ∃ n, ∀ t, R (x,n,t) = true := by
    rw [candidate_iff]
    simp [allFacts,counterexampleStages]
  have hn : ¬ Candidate allFacts (counterexampleStages R x) ∅ := by
    rw [candidate_iff]
    rintro ⟨n,t,_,h⟩
    exact h 0 trivial
  exact ⟨by rw [dist_iff,or_iff_left hn,hc],hc⟩

open Nat.Partrec (Code)
open Nat.Partrec.Code

def quiet : Stages := fun _ _ => False
def pulse (c : Code) : Stages := fun n t => n = 0 ∧ (evaln t c 0).isSome = true

theorem pulse_computable :
    Computable (fun p : Code × ℕ => (evaln p.2 p.1 0).isSome) :=
  (Primrec.option_isSome.comp (primrec_evaln.comp
    ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))).to_comp

theorem pulse_iff (c : Code) : Candidate quiet (pulse c) ∅ ↔ (eval c 0).Dom := by
  rw [candidate_iff]
  constructor
  · rintro ⟨_,t,⟨_,ht⟩,_⟩
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ht
    exact (evaln_sound (c := c) (n := 0) (x := x) (k := t) hx).fst
  · intro h
    obtain ⟨t,ht⟩ := evaln_complete.mp (Part.get_mem h)
    exact ⟨0,t,⟨rfl,Option.isSome_iff_exists.mpr ⟨_,ht⟩⟩,fun _ h => h⟩

theorem no_candidate_decider : ¬ ComputablePred (fun c : Code => Candidate quiet (pulse c) ∅) :=
  fun h => ComputablePred.halting_problem 0 (h.of_eq pulse_iff)

theorem no_dist_decider : ¬ ComputablePred (fun c : Code => Dist quiet (pulse c)) := by
  intro h
  apply no_candidate_decider
  apply h.of_eq
  intro c
  rw [dist_iff,or_iff_left]
  rw [candidate_iff]
  rintro ⟨_,_,hfalse,_⟩
  exact hfalse

end EinsteinTest.Recognition
