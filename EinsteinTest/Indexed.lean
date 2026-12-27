import EinsteinTest.Undecidable

namespace EinsteinTest.Recognition
open Nat.Partrec (Code)
open Nat.Partrec.Code

def emitted (c : Code) : Stages := fun n t => (evaln t c n).isSome = true

theorem prediction_dom (c : Code) (n : ℕ) :
    n ∈ predictions (emitted c) ↔ (eval c n).Dom := by
  rw [show n ∈ predictions (emitted c) ↔ _ from atom_iff (emitted c) n]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
    exact (evaln_sound (k := t) (c := c) (n := n) (x := x) hx).fst
  · intro h
    obtain ⟨t,ht⟩ := evaln_complete.mp (Part.get_mem h)
    exact ⟨t,Option.isSome_iff_exists.mpr ⟨_,ht⟩⟩

/-- Compile the search for a negative instance. Only the input x varies. -/
theorem compile_counterexamples (R : ℕ × ℕ × ℕ → Bool) (hc : Computable R) :
    ∃ g : ℕ → Code, Computable g ∧
      ∀ x n, (eval (g x) n).Dom ↔ ∃ t, R (x,n,t) = false := by
  let f : ℕ → ℕ → Option ℕ := fun y t =>
    cond (R ((Nat.unpair y).1,(Nat.unpair y).2,t)) none (some 0)
  have hu : Computable (fun v : ℕ × ℕ => Nat.unpair v.1) :=
    Computable.unpair.comp Computable.fst
  have h : Computable₂ f :=
    Computable.cond
      (hc.comp ((Computable.fst.comp hu).pair ((Computable.snd.comp hu).pair Computable.snd)))
      (Computable.const none) (Computable.const (some 0))
  obtain ⟨c,he⟩ := exists_code.mp (Partrec.nat_iff.mp (Partrec.rfindOpt h))
  refine ⟨fun x => curry c x, (primrec₂_curry.comp (Primrec.const c) Primrec.id).to_comp,?_⟩
  intro x n
  rw [eval_curry,he,Nat.rfindOpt_dom]
  simp only [f,Nat.unpair_pair]
  apply exists_congr
  intro t
  cases R (x,n,t) <;> simp

abbrev Input := Code × Code
def DTest (p : Input) := Dist (emitted p.1) (emitted p.2)
def CTest (p : Input) := Candidate (emitted p.1) (emitted p.2) ∅
def HardTwo (P : Input → Prop) : Prop :=
  ∀ R : ℕ × ℕ × ℕ → Bool, Computable R →
    ∃ f : ℕ → Input, Computable f ∧ ∀ x, P (f x) ↔ ∃ n, ∀ t, R (x,n,t) = true

theorem simultaneous_reduction (R : ℕ × ℕ × ℕ → Bool) (hc : Computable R) :
    ∃ f : ℕ → Input, Computable f ∧
     ∀ x, (DTest (f x) ↔ ∃ n, ∀ t, R (x,n,t) = true) ∧
          (CTest (f x) ↔ ∃ n, ∀ t, R (x,n,t) = true) := by
  obtain ⟨g,hg,he⟩ := compile_counterexamples R hc
  refine ⟨fun x => (g x,Code.zero), hg.pair (Computable.const _), ?_⟩
  intro x
  have h₁ : predictions (emitted (g x)) = predictions (counterexampleStages R x) := by
    ext n
    rw [prediction_dom,he]
    exact (atom_iff (counterexampleStages R x) n).symm
  have h₂ : predictions (emitted Code.zero) = predictions allFacts := by
    ext n
    rw [prediction_dom]
    exact iff_of_true (by rw [eval]; exact True.intro) ((atom_iff allFacts n).2 ⟨0,trivial⟩)
  change (Dist (emitted (g x)) (emitted Code.zero) ↔ _) ∧
    (Candidate (emitted (g x)) (emitted Code.zero) ∅ ↔ _)
  unfold Dist Candidate
  rw [h₁,h₂]
  exact two_quantifiers R x

theorem joint_hardness : HardTwo DTest ∧ HardTwo CTest := by
  constructor
  · intro R h
    obtain ⟨f,hf,he⟩ := simultaneous_reduction R h
    exact ⟨f,hf,fun x => (he x).1⟩
  · intro R h
    obtain ⟨f,hf,he⟩ := simultaneous_reduction R h
    exact ⟨f,hf,fun x => (he x).2⟩

abbrev Arguments := Input × (Bool × ℕ × ℕ) × ℕ
def sideA (p : Arguments) := p.1.1
def sideB (p : Arguments) := p.1.2
def flipBit (both : Bool) (p : Arguments) := cond both p.2.1.1 false
def slot (p : Arguments) := p.2.1.2.1
def seenAt (c : Arguments → Code) (t : Arguments → ℕ) (p : Arguments) :=
  (evaln (t p) (c p) (slot p)).isSome

theorem seenAt_computable {c : Arguments → Code} {t : Arguments → ℕ}
    (hc : Computable c) (ht : Computable t) : Computable (seenAt c t) := by
  have hn : Computable slot :=
    Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.snd))
  exact (Primrec.option_isSome.comp primrec_evaln).to_comp.comp ((ht.pair hc).pair hn)

theorem flip_pos (both : Bool) : Computable (fun p => cond (flipBit both p) (sideA p) (sideB p)) ∧
    Computable (fun p => cond (flipBit both p) (sideB p) (sideA p)) := by
  have ha : Computable sideA := Computable.fst.comp Computable.fst
  have hb : Computable sideB := Computable.snd.comp Computable.fst
  have h : Computable (flipBit both) :=
    Computable.cond (Computable.const both)
      (Computable.fst.comp (Computable.fst.comp Computable.snd)) (Computable.const false)
  exact ⟨h.cond ha hb,h.cond hb ha⟩

def test (both : Bool) (p : Arguments) : Bool :=
  cond (seenAt (fun v => cond (flipBit both v) (sideA v) (sideB v)) (fun v => v.2.1.2.2) p)
    (cond (seenAt (fun v => cond (flipBit both v) (sideB v) (sideA v)) (fun v => v.2.2) p)
      false true) false

theorem test_computable (both : Bool) : Computable (test both) := by
  have ht : Computable (fun p : Arguments => p.2.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.snd))
  have hu : Computable (fun p : Arguments => p.2.2) := Computable.snd.comp Computable.snd
  exact Computable.cond (seenAt_computable (flip_pos both).1 ht)
    ((seenAt_computable (flip_pos both).2 hu).cond
      (Computable.const false) (Computable.const true)) (Computable.const false)

def UpperTwo (P : Input → Prop) : Prop :=
  ∃ R : Arguments → Bool, Computable R ∧ ∀ x, P x ↔ ∃ w, ∀ t, R (x,w,t) = true

theorem sign_test (a b : Code) (n t : ℕ) :
    (∀ u, (cond (evaln t b n).isSome
      (cond (evaln u a n).isSome false true) false) = true) ↔
    emitted b n t ∧ ∀ u, ¬ emitted a n u := by
  unfold emitted
  cases (evaln t b n).isSome <;> simp

theorem membership : UpperTwo DTest ∧ UpperTwo CTest := by
  constructor
  · refine ⟨test true,test_computable _,?_⟩
    rintro ⟨a,b⟩
    simp only [DTest,dist_iff,candidate_iff]
    constructor
    · rintro (⟨n,t,h⟩|⟨n,t,h⟩)
      · exact ⟨(false,n,t),(sign_test a b n t).2 h⟩
      · exact ⟨(true,n,t),(sign_test b a n t).2 h⟩
    · rintro ⟨⟨s,n,t⟩,h⟩
      cases s
      · exact Or.inl ⟨n,t,(sign_test a b n t).1 h⟩
      · exact Or.inr ⟨n,t,(sign_test b a n t).1 h⟩
  · refine ⟨test false,test_computable _,?_⟩
    rintro ⟨a,b⟩
    simp only [CTest,candidate_iff]
    constructor
    · rintro ⟨n,t,h⟩
      exact ⟨(false,n,t),(sign_test a b n t).2 h⟩
    · rintro ⟨⟨_,n,t⟩,h⟩
      exact ⟨n,t,(sign_test a b n t).1 h⟩

theorem atomic_completeness : (UpperTwo DTest ∧ HardTwo DTest) ∧
    (UpperTwo CTest ∧ HardTwo CTest) :=
  ⟨⟨membership.1,joint_hardness.1⟩,⟨membership.2,joint_hardness.2⟩⟩

end EinsteinTest.Recognition
