module

public import HigherToposTheory.Chapter2.RelativeSliceFibrations

/-!
# The projection of a simplicial undercategory

The undercategory projection in HTT Corollary 2.1.2.2 (April 9, 2017,
printed p. 61, PDF p. 79) restricts a join extension to its free right
factor. For an empty fixed diagram, this projection is an isomorphism
by the left unit of the join. The slices of a terminal ambient simplicial
set are terminal. These two observations specialize the relative
undercategory comparison to the projection and give the same-ambient
case of Proposition 2.1.2.5.

Keima Akasaka's [shared projection theorem](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/UndercategoryLeftFibration.lean)
proves the same result in the join-extension model. The proof here
specializes the Book's relative theorem, which uses the shared joined
pushout proof.
-/

public section

open CategoryTheory Limits SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The undercategory projection retains the free right factor of a join extension. -/
def simplicialUndercategoryProjection {K C : SSet.{u}} (p : K ⟶ C) :
    simplicialUndercategory p ⟶ C :=
  simplicialJoinInr K (simplicialUndercategory p) ≫
    (simplicialUndercategoryHomEquiv p _ (𝟙 _)).val

/-- The projection of any probe is the restriction of its extension to the free right factor. -/
theorem simplicialUndercategoryProjection_homEquiv {K C T : SSet.{u}}
    (p : K ⟶ C) (f : T ⟶ simplicialUndercategory p) :
    f ≫ simplicialUndercategoryProjection p =
      simplicialJoinInr K T ≫ (simplicialUndercategoryHomEquiv p T f).val := by
  have h := simplicialUndercategoryHomEquiv_naturality p f (𝟙 (simplicialUndercategory p))
  rw [Category.comp_id] at h
  rw [h, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  rfl

/-- Restricting the diagram and changing the ambient simplicial set commutes with projection. -/
theorem simplicialUndercategoryChange_projection {K L X Y : SSet.{u}}
    (p : L ⟶ X) {r : K ⟶ Y} (k : K ⟶ L) (q : X ⟶ Y) (h : k ≫ p ≫ q = r) :
    simplicialUndercategoryChange p k q h ≫ simplicialUndercategoryProjection r =
      simplicialUndercategoryProjection p ≫ q := by
  rw [simplicialUndercategoryProjection_homEquiv]
  have hc := simplicialUndercategoryHomEquiv_change p k q h (𝟙 (simplicialUndercategory p))
  rw [Category.id_comp] at hc
  rw [hc, ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp, ← Category.assoc]
  rfl

/-- The undercategory projection of a diagram on an initial shape is an isomorphism. -/
theorem isIso_simplicialUndercategoryProjection_of_isInitial {K C : SSet.{u}}
    (hK : IsInitial K) (p : K ⟶ C) :
    IsIso (simplicialUndercategoryProjection p) := by
  let e := simplicialJoinLeftUnitIso hK C
  let f : C ⟶ simplicialUndercategory p := (simplicialUndercategoryHomEquiv p C).symm
    ⟨e.inv, hK.hom_ext _ _⟩
  have hinv : f ≫ simplicialUndercategoryProjection p = 𝟙 C := by
    rw [simplicialUndercategoryProjection_homEquiv]
    change simplicialJoinInr K C ≫
      (simplicialUndercategoryHomEquiv p C ((simplicialUndercategoryHomEquiv p C).symm
        ⟨e.inv, hK.hom_ext _ _⟩)).val = 𝟙 C
    rw [Equiv.apply_symm_apply, ← simplicialJoinLeftUnitIso_hom hK C]
    exact e.hom_inv_id
  refine ⟨⟨f, ?_, hinv⟩⟩
  let Z := simplicialUndercategory p
  apply (simplicialUndercategoryHomEquiv p Z).injective
  apply Subtype.ext
  let j := simplicialJoinLeftUnitIso hK Z
  apply (cancel_epi j.hom).1
  rw [simplicialJoinLeftUnitIso_hom, ← simplicialUndercategoryProjection_homEquiv,
    ← simplicialUndercategoryProjection_homEquiv, Category.assoc, hinv, Category.comp_id,
    Category.id_comp]

private def isTerminal_simplicialUndercategory_of_terminal {K : SSet.{u}}
    (p : K ⟶ ⊤_ SSet.{u}) : IsTerminal (simplicialUndercategory p) := by
  refine IsTerminal.ofUniqueHom
    (fun T ↦ (simplicialUndercategoryHomEquiv p T).symm
      ⟨terminal.from _, terminalIsTerminal.hom_ext _ _⟩) fun T z ↦ ?_
  apply (simplicialUndercategoryHomEquiv p T).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact terminalIsTerminal.hom_ext _ _

private abbrev terminalRelativeUndercategoryFst {A B C : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ C) :
    relativeSimplicialUndercategory k p (terminal.from C) ⟶ simplicialUndercategory (k ≫ p) :=
  pullback.fst
    (simplicialUndercategoryChange (r := k ≫ p ≫ terminal.from C) (k ≫ p)
      (𝟙 A) (terminal.from C) (by simp))
    (simplicialUndercategoryChange (r := k ≫ p ≫ terminal.from C) (p ≫ terminal.from C)
      k (𝟙 _) (by simp))

private theorem isIso_terminalRelativeUndercategoryFst {A B C : SSet.{u}}
    (k : A ⟶ B) (p : B ⟶ C) : IsIso (terminalRelativeUndercategoryFst k p) := by
  let q := terminal.from C
  let r := simplicialUndercategoryChange (r := k ≫ p ≫ q) (p ≫ q) k (𝟙 _) (by simp)
  let : IsIso r := isIso_of_isTerminal
    (isTerminal_simplicialUndercategory_of_terminal (p ≫ q))
    (isTerminal_simplicialUndercategory_of_terminal (k ≫ p ≫ q)) r
  change IsIso (pullback.fst _ r)
  infer_instance

/-- The actual undercategory of any diagram in a quasicategory projects
by a left fibration (HTT Corollary 2.1.2.2). -/
theorem isLeftFibration_simplicialUndercategoryProjection {K C : SSet.{u}}
    [SSet.Quasicategory C] (p : K ⟶ C) :
    IsLeftFibration (simplicialUndercategoryProjection p) := by
  let k := (⊥ : K.Subcomplex).ι
  let q := terminal.from C
  let post := simplicialUndercategoryProjection (k ≫ p)
  let : Mono k := inferInstanceAs (Mono (⊥ : K.Subcomplex).ι)
  let : IsIso post :=
    isIso_simplicialUndercategoryProjection_of_isInitial Subcomplex.isInitialBot (k ≫ p)
  let : IsIso (terminalRelativeUndercategoryFst k p) := isIso_terminalRelativeUndercategoryFst k p
  intro n i hi
  let j := (horn (n + 1) i).ι
  let : HasLiftingProperty j (simplicialUndercategoryRelativeComparison k p q) :=
    isLeftFibration_simplicialUndercategoryRelativeComparison k p q n i hi
  have h := (simplicialUndercategoryChange_projection (r := k ≫ p) p k (𝟙 C) (by simp)).trans
    (Category.comp_id _)
  rw [← simplicialUndercategoryRelativeComparison_fst k p q] at h
  rw [← h]
  change HasLiftingProperty j ((simplicialUndercategoryRelativeComparison k p q ≫
      pullback.fst _ _) ≫ post)
  infer_instance

/-- The undercategory of any simplicial diagram in a quasicategory is a quasicategory. -/
theorem quasicategory_simplicialUndercategory {K C : SSet.{u}}
    [SSet.Quasicategory C] (p : K ⟶ C) : (simplicialUndercategory p).Quasicategory := by
  have h := isLeftFibration_simplicialUndercategoryProjection p
  let : SSet.InnerFibration (simplicialUndercategoryProjection p) :=
    ⟨fun _ _ _ ⟨i, _, hi⟩ => h _ i hi⟩
  exact SSet.quasicategory_of_innerFibration (simplicialUndercategoryProjection p)

/-- Within a quasicategory, restriction of an undercategory along a monomorphism
is a left fibration. -/
theorem isLeftFibration_simplicialUndercategoryRestrict
    {A B C : SSet.{u}} [SSet.Quasicategory C] (k : A ⟶ B) [Mono k]
    (p : B ⟶ C) :
    IsLeftFibration (simplicialUndercategoryChange (r := k ≫ p) p k (𝟙 C) (by simp)) := by
  let q := terminal.from C
  let : IsIso (terminalRelativeUndercategoryFst k p) := isIso_terminalRelativeUndercategoryFst k p
  intro n i hi
  let j := (horn (n + 1) i).ι
  let : HasLiftingProperty j (simplicialUndercategoryRelativeComparison k p q) :=
    isLeftFibration_simplicialUndercategoryRelativeComparison k p q n i hi
  rw [← simplicialUndercategoryRelativeComparison_fst k p q]
  infer_instance

/-- A right-anodyne diagram restriction within a quasicategory gives a
trivial Kan fibration of undercategories. -/
theorem trivialKanFibrations_simplicialUndercategoryRestrict
    {A B C : SSet.{u}} [SSet.Quasicategory C] (k : A ⟶ B) (hk : IsRightAnodyne k)
    (p : B ⟶ C) :
    trivialKanFibrations (simplicialUndercategoryChange (r := k ≫ p) p k (𝟙 C) (by simp)) := by
  let q := terminal.from C
  let : IsIso (terminalRelativeUndercategoryFst k p) := isIso_terminalRelativeUndercategoryFst k p
  apply (trivialKanFibrations_iff _).2
  intro n
  let : HasLiftingProperty (boundary n).ι (simplicialUndercategoryRelativeComparison k p q) :=
    (trivialKanFibrations_iff _).1
      (trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne k hk p q) n
  rw [← simplicialUndercategoryRelativeComparison_fst k p q]
  infer_instance

end

end HigherToposTheory
