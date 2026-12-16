import Std

namespace SemanticOperations

abbrev Worlds (World : Type) := World → Prop

def included {World : Type} (s p : Worlds World) : Prop :=
  ∀ world, s world → p world

def isDownwardClosed {World : Type} (issue : Worlds World → Prop) : Prop :=
  ∀ ⦃s candidate⦄, issue candidate → included s candidate → issue s

def supportsAlternative {World : Type}
    (alternatives : Worlds World → Prop) (s : Worlds World) : Prop :=
  ∃ candidate, alternatives candidate ∧ included s candidate

/-- The admissible states of any downward-closed issue form a family of
    alternatives that recovers exactly its support predicate. Over finitely
    many worlds the family can be tabulated as indexed alternatives. -/
theorem support_representation {World : Type} (issue : Worlds World → Prop)
    (closed : isDownwardClosed issue) (state : Worlds World) :
    supportsAlternative issue state ↔ issue state := by
  constructor
  · rintro ⟨candidate, member, contains⟩
    exact closed (candidate := candidate) member contains
  · intro member
    exact ⟨state, member, fun _ supported => supported⟩

inductive PartialTruth where
  | undefined
  | no
  | yes

def encode : PartialTruth → Bool × Bool
  | .undefined => (false, false)
  | .no => (true, false)
  | .yes => (true, true)

def decode : Bool × Bool → PartialTruth
  | (false, _) => .undefined
  | (true, false) => .no
  | (true, true) => .yes

theorem decode_encode (x : PartialTruth) : decode (encode x) = x := by
  cases x <;> rfl

def liftBinary (truth defined : (Bool × Bool) → (Bool × Bool) → Bool)
    (left right : Bool × Bool) : Bool × Bool :=
  let valid := defined left right
  (valid, valid && truth left right)

def truthRule (f : PartialTruth → PartialTruth → PartialTruth)
    (left right : Bool × Bool) : Bool :=
  (encode (f (decode left) (decode right))).2

def definednessRule (f : PartialTruth → PartialTruth → PartialTruth)
    (left right : Bool × Bool) : Bool :=
  (encode (f (decode left) (decode right))).1

/-- Choosing the two projections of a pointwise partial truth operation
    recovers that operation on its canonical two-mask representation. -/
theorem lift_representation (f : PartialTruth → PartialTruth → PartialTruth)
    (left right : PartialTruth) :
    liftBinary (truthRule f) (definednessRule f) (encode left) (encode right) =
      encode (f left right) := by
  simp only [liftBinary, truthRule, definednessRule, decode_encode]
  cases f left right <;> rfl

abbrev Update (Before After Value : Type) := Before → Value × After

def thenWith {Before Middle After A B : Type} (first : Update Before Middle A)
    (next : A → Update Middle After B) : Update Before After B :=
  fun before =>
    let (value, middle) := first before
    next value middle

theorem then_with_assoc {Before Middle Later After A B C : Type}
    (first : Update Before Middle A) (next : A → Update Middle Later B)
    (last : B → Update Later After C) :
    thenWith (thenWith first next) last =
      thenWith first (fun value => thenWith (next value) last) := rfl

end SemanticOperations
