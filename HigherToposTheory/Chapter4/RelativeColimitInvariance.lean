module

public import HigherToposTheory.Chapter2.CartesianOvercategories
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter2.RelativeUndercategories
public import HigherToposTheory.Chapter2.SliceCategoricalEquivalences
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.JoinedAnodyneExtensions
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.RelativeSliceFibrations
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalUndercategories
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite

/-!
# Invariance and coCartesian lifting of relative colimits

HTT Propositions 4.3.1.6, 4.3.1.7, and 4.3.1.8 (April 9, 2017, printed pp. 262–264,
[PDF pp. 280–282](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=280)).

Following HTT Definition 4.3.1.1 (printed p. 261, PDF p. 279), a cone `q : K ⋆ Δ[0] ⟶ C` is a
`p`-colimit diagram for `p : C ⟶ D` when the relative undercategory comparison
`simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) q p` is a trivial Kan
fibration (`trivialKanFibrations`).

## Main results

- **Proposition 4.3.1.6**
  (`trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCategoricalEquivalence`):
  Given a commutative square `p ≫ g = f ≫ p'` of ∞-categories where `p` and `p'` are inner
  fibrations and `f`, `g` are categorical equivalences, a cone `q : K ⋆ Δ[0] ⟶ C` is a
  `p`-colimit diagram if and only if `q ≫ f` is a `p'`-colimit diagram.
- **Proposition 4.3.1.7**
  (`trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal`):
  For an inner fibration `p : C ⟶ D` of ∞-categories, a cofinal map `i : A ⟶ B`, and a cone
  `q : B ⋆ Δ[0] ⟶ C`, `q` is a `p`-colimit diagram if and only if `(i ⋆ 𝟙 Δ[0]) ≫ q` is a
  `p`-colimit diagram.
- **Proposition 4.3.1.8**
  (`exists_relativeColimit_of_isCofinal_of_isCocartesianFibration`):
  For a coCartesian fibration `p : C ⟶ D` of ∞-categories, a cofinal map `i : A ⟶ B`, a diagram
  `q : B ⟶ C`, and a cone `q' : B ⋆ Δ[0] ⟶ D` extending `q ≫ p`, if `i ≫ q` admits a
  `p`-colimit diagram lifting `(i ⋆ 𝟙 Δ[0]) ≫ q'`, then `q` admits a `p`-colimit diagram lifting
  `q'`.

## Supporting infrastructure

- `quasicategoryIsofibrations_of_isLeftFibration`: every left fibration is a quasicategory
  isofibration.
- `simplicialUndercategoryOpIso`: `(C_{q/}).op ≅ (C.op)_{/q.op}`, intertwining postcomposition
  on undercategories with postcomposition on overcategories.
- `IsCocartesianFibration.isCocartesianFibration_simplicialUndercategoryPostcomp`: postcomposition
  `C_{q/} ⟶ D_{(q ≫ p)/}` of a coCartesian fibration is a coCartesian fibration.
- `IsCocartesianFibration.quasicategoryIsofibrations`: every coCartesian fibration over a
  quasicategory is a quasicategory isofibration.
- `isCofinal_simplicialJoin_map_id_point`: for every `i : A ⟶ B`, `i ⋆ 𝟙 Δ[0]` is cofinal.
- `isRightAnodyne_simplicialJoin_map_id`: right-anodyne maps are preserved by `A ⋆ _`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Private simplicial-join and undercategory utilities -/

private theorem innerFibration_of_isPullback' {X' X S' S : SSet.{u}}
    {fst : X' ⟶ X} {snd : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (pb : IsPullback fst snd p g) (hp : InnerFibration p) : InnerFibration snd :=
  (SSet.innerFibration_iff snd).2
    (SSet.innerFibrations.of_isPullback pb ((SSet.innerFibration_iff p).1 hp))

private theorem undercategoryChange_id_hom {A B X S : SSet.{u}}
    (p : B ⟶ X) {r : A ⟶ S} (i : A ⟶ B) (q : X ⟶ S) (h : i ≫ p ≫ q = r) :
    (simplicialUndercategoryHomEquiv r (simplicialUndercategory p)
      (simplicialUndercategoryChange p i q h)).val =
    simplicialJoinBifunctor.map (i ×ₘ 𝟙 _) ≫
      (simplicialUndercategoryHomEquiv p _ (𝟙 _)).val ≫ q := by
  simpa only [Category.id_comp] using simplicialUndercategoryHomEquiv_change p i q h (𝟙 _)

private theorem undercategoryChange_comp' {A B C' X Y Z : SSet.{u}}
    (p : C' ⟶ X) {r : B ⟶ Y} {s : A ⟶ Z}
    (i : B ⟶ C') (q : X ⟶ Y) (h₁ : i ≫ p ≫ q = r)
    (j : A ⟶ B) (t : Y ⟶ Z) (h₂ : j ≫ r ≫ t = s) :
    simplicialUndercategoryChange p i q h₁ ≫ simplicialUndercategoryChange r j t h₂ =
      simplicialUndercategoryChange p (j ≫ i) (q ≫ t)
        (by rw [Category.assoc, ← Category.assoc i, ← Category.assoc (i ≫ p),
          Category.assoc i, h₁, h₂]) := by
  apply (simplicialUndercategoryHomEquiv s (simplicialUndercategory p)).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_change, undercategoryChange_id_hom,
    undercategoryChange_id_hom, ← Category.assoc (simplicialJoinBifunctor.map _),
    ← Category.assoc (simplicialJoinBifunctor.map _), ← CategoryTheory.Functor.map_comp,
    prod_comp, Category.id_comp, Category.assoc, Category.assoc]

private theorem undercategoryChange_congr' {A B X S : SSet.{u}}
    {p : B ⟶ X} {r : A ⟶ S} {i₁ i₂ : A ⟶ B} {q₁ q₂ : X ⟶ S}
    {h₁ : i₁ ≫ p ≫ q₁ = r} {h₂ : i₂ ≫ p ≫ q₂ = r}
    (hi : i₁ = i₂) (hq : q₁ = q₂) :
    simplicialUndercategoryChange p i₁ q₁ h₁ = simplicialUndercategoryChange p i₂ q₂ h₂ := by
  subst hi; subst hq; rfl

private theorem categoricalAnodyneExtensions_op' {A B : SSet.{u}} {i : A ⟶ B}
    (hi : SSet.categoricalAnodyneExtensions i) :
    SSet.categoricalAnodyneExtensions (SSet.opFunctor.map i) := by
  let : Mono i := hi.1
  exact ⟨inferInstanceAs (Mono (SSet.opEquivalence.functor.map i)),
    (SSet.categoricalEquivalences_op_iff i).2 hi.2⟩

private theorem categoricalFibrations_op_iff' {X S : SSet.{u}} (p : X ⟶ S) :
    SSet.categoricalFibrations (SSet.opFunctor.map p) ↔ SSet.categoricalFibrations p := by
  constructor
  · intro hp A B i hi
    exact (SSet.opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence i p).1
      (hp _ (categoricalAnodyneExtensions_op' hi))
  · intro hp A B i hi
    exact (SSet.opEquivalence.toAdjunction.hasLiftingProperty_iff i p).1
      (hp _ (categoricalAnodyneExtensions_op' hi))

private abbrev joinOpIso (X Y : SSet.{u}) :
    (simplicialJoin X Y).op ≅ simplicialJoin Y.op X.op :=
  LeanFormalizations.Quasicategories.simplicialJoinOpIso X Y

private theorem joinOpIso_inl (X Y : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInl X Y) ≫ (joinOpIso X Y).hom =
      simplicialJoinInr Y.op X.op :=
  LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl X Y

private theorem joinOpIso_inr (X Y : SSet.{u}) :
    SSet.opFunctor.map (simplicialJoinInr X Y) ≫ (joinOpIso X Y).hom =
      simplicialJoinInl Y.op X.op :=
  LeanFormalizations.Quasicategories.simplicialJoinOpIso_inr X Y

private theorem joinOpIso_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') :
    SSet.opFunctor.map (simplicialJoinBifunctor.map (f ×ₘ g)) ≫ (joinOpIso X' Y').hom =
      (joinOpIso X Y).hom ≫
        simplicialJoinBifunctor.map (SSet.opFunctor.map g ×ₘ SSet.opFunctor.map f) :=
  LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality f g

/-! ### Section 1: Isofibrations, undercategory duality, and coCartesian undercategories -/

/-- Every left fibration is a quasicategory isofibration (dual to
`quasicategoryIsofibrations_of_isRightFibration`). -/
theorem quasicategoryIsofibrations_of_isLeftFibration {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : IsLeftFibration p) : SSet.quasicategoryIsofibrations p := by
  rw [isLeftFibration_iff_leftFibrations] at hp
  rw [SSet.quasicategoryIsofibrations_iff]
  refine ⟨(SSet.innerFibration_iff p).2
    (LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ hp),
    ⟨fun {a b} sq ↦ ?_⟩⟩
  let : (SSet.coherentIso.{u}).KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ SSet.coherentIso.rlp_terminal_from j
      (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  have hq : LeanFormalizations.Quasicategories.leftFibrations (pullback.snd p b) :=
    LeanFormalizations.Quasicategories.leftFibrations.of_isPullback
      (IsPullback.of_hasPullback p b) hp
  have : HomotopicalAlgebra.Fibration (pullback.snd p b) :=
    LeanFormalizations.Quasicategories.fibration_of_leftFibrations_of_kanComplex _ hq
  have han : SSet.anodyneExtensions SSet.coherentIso.sourceInclusion.{u} :=
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_le_anodyneExtensions _
      LeanFormalizations.Quasicategories.leftAnodyneExtensions_coherentSource
  have sq' : CommSq (pullback.lift a SSet.coherentIso.sourceInclusion sq.w)
      SSet.coherentIso.sourceInclusion (pullback.snd p b) (𝟙 _) := ⟨by simp⟩
  have := han _ (HomotopicalAlgebra.mem_fibrations (pullback.snd p b))
  refine ⟨⟨{ l := sq'.lift ≫ pullback.fst p b, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [sq'.fac_left_assoc, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, sq'.fac_right_assoc, Category.id_comp]

private theorem trivialKanFibrations_iff_categoricalEquivalences_of_isLeftFibration
    {X S : SSet.{u}} [S.Quasicategory] {f : X ⟶ S} (hf : IsLeftFibration f) :
    trivialKanFibrations f ↔ SSet.categoricalEquivalences f := by
  have hcf : SSet.categoricalFibrations f :=
    (SSet.categoricalFibrations_iff_quasicategoryIsofibrations f).2
      (quasicategoryIsofibrations_of_isLeftFibration hf)
  rw [trivialKanFibrations_eq_rlp_monomorphisms,
    ← SSet.categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hcf, h⟩⟩

/-- For any commutative square whose horizontal maps are categorical equivalences and whose
vertical maps are left fibrations over quasicategories, the left vertical map is a trivial Kan
fibration if and only if the right vertical map is. -/
private theorem trivialKanFibrations_iff_of_square_categoricalEquivalences
    {A B C D : SSet.{u}} [B.Quasicategory] [D.Quasicategory]
    {f : A ⟶ B} {g : C ⟶ D} {u : A ⟶ C} {v : B ⟶ D}
    (hsq : f ≫ v = u ≫ g) (hf : IsLeftFibration f) (hg : IsLeftFibration g)
    (hu : SSet.categoricalEquivalences u) (hv : SSet.categoricalEquivalences v) :
    trivialKanFibrations f ↔ trivialKanFibrations g := by
  rw [trivialKanFibrations_iff_categoricalEquivalences_of_isLeftFibration hf,
    trivialKanFibrations_iff_categoricalEquivalences_of_isLeftFibration hg]
  constructor
  · intro hf'
    have hfv : SSet.categoricalEquivalences (f ≫ v) := SSet.categoricalEquivalences.comp_mem _ _ hf' hv
    rw [hsq] at hfv
    exact SSet.categoricalEquivalences.of_precomp u g hu hfv
  · intro hg'
    have hug : SSet.categoricalEquivalences (u ≫ g) := SSet.categoricalEquivalences.comp_mem _ _ hu hg'
    rw [← hsq] at hug
    exact SSet.categoricalEquivalences.of_postcomp f v hv hug

private theorem isRightAnodyne_iff_op_isLeftAnodyne {A B : SSet.{u}} (f : A ⟶ B) :
    IsRightAnodyne f ↔ IsLeftAnodyne (SSet.opFunctor.map f) := by
  constructor
  · intro hf X Y p hp
    have hpOp : IsRightFibration (SSet.opFunctor.map p) :=
      (isLeftFibration_iff_op_isRightFibration p).1 hp
    have h1 : HasLiftingProperty f (SSet.opFunctor.map p) := hf _ hpOp
    have h2 : HasLiftingProperty (SSet.opFunctor.map f)
        (SSet.opFunctor.map (SSet.opFunctor.map p)) :=
      (SSet.opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence f
        (SSet.opFunctor.map p)).2 h1
    let e : Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map p)) ≅ Arrow.mk p :=
      Arrow.isoMk (SSet.opEquivalence.counitIso.app X) (SSet.opEquivalence.counitIso.app Y)
        (SSet.opEquivalence.counitIso.hom.naturality p).symm
    exact (HasLiftingProperty.iff_of_arrow_iso_right (SSet.opFunctor.map f) e).1 h2
  · intro hf X Y p hp
    have hpOp : IsLeftFibration (SSet.opFunctor.map p) :=
      (isRightFibration_iff_op_isLeftFibration p).1 hp
    exact (SSet.opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence f p).1 (hf _ hpOp)

private theorem joinExtensionsOpIso_postcomp {K C D : SSet.{u}} (q : K ⟶ C) (p : C ⟶ D) :
    SSet.opFunctor.map (LeanFormalizations.Quasicategories.joinExtensionsPostcomp q p) ≫
        (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ p)).hom =
      (LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
          (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫
        (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
          (SSet.opFunctor.map_comp q p).symm)).hom := by
  have hcast_right : ∀ {g : K.op ⟶ D.op} (hg : SSet.opFunctor.map q ≫ SSet.opFunctor.map p = g)
      (d : SimplexCategoryᵒᵖ)
      (x : (LeanFormalizations.Quasicategories.leftJoinExtensions
        (SSet.opFunctor.map q ≫ SSet.opFunctor.map p)).obj d),
      (((eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hg)).hom.app d)
        x).right = x.right := by
    rintro _ rfl d x; rfl
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  have hL : (((SSet.opFunctor.map (LeanFormalizations.Quasicategories.joinExtensionsPostcomp q p) ≫
      (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ p)).hom).app d) s).right =
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K d.unop).inv ≫
        SSet.opFunctor.map ((SSet.opObjEquiv s).right ≫ p) :=
    LeanFormalizations.Quasicategories.joinExtensionsOpIso_hom_app_right (q ≫ p) d _
  have hR : (((LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
      LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
        (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫
      (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
        (SSet.opFunctor.map_comp q p).symm)).hom).app d s).right =
      ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso K d.unop).inv ≫
        SSet.opFunctor.map (SSet.opObjEquiv s).right) ≫ SSet.opFunctor.map p := by
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [hcast_right (SSet.opFunctor.map_comp q p).symm d]
    change (((LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom.app d s).right) ≫
        SSet.opFunctor.map p = _
    rw [LeanFormalizations.Quasicategories.joinExtensionsOpIso_hom_app_right]
    rfl
  rw [hL, hR, Category.assoc]
  exact congrArg (_ ≫ ·) (SSet.opFunctor.map_comp _ _)

/-- The simplicial opposite of the Book undercategory `C_{q/}` is isomorphic to the Book
overcategory `(C.op)_{/q.op}`. -/
def simplicialUndercategoryOpIso {K C : SSet.{u}} (q : K ⟶ C) :
    (simplicialUndercategory q).op ≅ simplicialOvercategory (SSet.opFunctor.map q) :=
  SSet.opFunctor.mapIso (simplicialUndercategoryIsoShared q) ≪≫
    LeanFormalizations.Quasicategories.joinExtensionsOpIso q ≪≫
    (simplicialOvercategoryIsoShared (SSet.opFunctor.map q)).symm

/-- `simplicialUndercategoryOpIso` intertwines `simplicialUndercategoryPostcomp q p` with
`simplicialOvercategoryPostcomp (opFunctor.map q) (opFunctor.map p)`. -/
theorem simplicialUndercategoryOpIso_postcomp {K C D : SSet.{u}} (q : K ⟶ C) (p : C ⟶ D) :
    SSet.opFunctor.map (simplicialUndercategoryPostcomp q p) ≫
        (simplicialUndercategoryOpIso (q ≫ p)).hom =
      (simplicialUndercategoryOpIso q).hom ≫
        simplicialOvercategoryPostcomp (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫
        (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp q p).symm)).hom := by
  have hcast : ∀ {g : K.op ⟶ D.op} (hg : SSet.opFunctor.map q ≫ SSet.opFunctor.map p = g),
      (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions hg)).hom ≫
        (simplicialOvercategoryIsoShared g).inv =
      (simplicialOvercategoryIsoShared (SSet.opFunctor.map q ≫ SSet.opFunctor.map p)).inv ≫
        (eqToIso (congrArg simplicialOvercategory hg)).hom := by
    rintro _ rfl; simp
  dsimp only [simplicialUndercategoryOpIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  calc SSet.opFunctor.map (simplicialUndercategoryPostcomp q p) ≫
        SSet.opFunctor.map (simplicialUndercategoryIsoShared (q ≫ p)).hom ≫
        (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ p)).hom ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (q ≫ p))).inv
      = (SSet.opFunctor.map (simplicialUndercategoryPostcomp q p ≫
            (simplicialUndercategoryIsoShared (q ≫ p)).hom) ≫
          (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ p)).hom) ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (q ≫ p))).inv := by
        simp only [SSet.opFunctor.map_comp, Category.assoc]
    _ = (SSet.opFunctor.map ((simplicialUndercategoryIsoShared q).hom ≫
            LeanFormalizations.Quasicategories.joinExtensionsPostcomp q p) ≫
          (LeanFormalizations.Quasicategories.joinExtensionsOpIso (q ≫ p)).hom) ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (q ≫ p))).inv := by
        rw [simplicialUndercategoryIsoShared_postcomp]
    _ = SSet.opFunctor.map (simplicialUndercategoryIsoShared q).hom ≫
        (LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
          (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫
        (eqToIso (congrArg LeanFormalizations.Quasicategories.leftJoinExtensions
          (SSet.opFunctor.map_comp q p).symm)).hom ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map (q ≫ p))).inv := by
        rw [SSet.opFunctor.map_comp (simplicialUndercategoryIsoShared q).hom]
        simp only [Category.assoc]
        rw [← Category.assoc
            (SSet.opFunctor.map (LeanFormalizations.Quasicategories.joinExtensionsPostcomp q p)),
          joinExtensionsOpIso_postcomp]
        simp only [Category.assoc]
    _ = SSet.opFunctor.map (simplicialUndercategoryIsoShared q).hom ≫
        (LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        (LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
          (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map q ≫ SSet.opFunctor.map p)).inv) ≫
        (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp q p).symm)).hom := by
        rw [hcast (SSet.opFunctor.map_comp q p).symm]
        simp only [Category.assoc]
    _ = (SSet.opFunctor.map (simplicialUndercategoryIsoShared q).hom ≫
        (LeanFormalizations.Quasicategories.joinExtensionsOpIso q).hom ≫
        (simplicialOvercategoryIsoShared (SSet.opFunctor.map q)).inv) ≫
        simplicialOvercategoryPostcomp (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫
        (eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp q p).symm)).hom := by
        have hOver : LeanFormalizations.Quasicategories.leftJoinExtensionsPostcomp
              (SSet.opFunctor.map q) (SSet.opFunctor.map p) ≫
            (simplicialOvercategoryIsoShared (SSet.opFunctor.map q ≫ SSet.opFunctor.map p)).inv =
            (simplicialOvercategoryIsoShared (SSet.opFunctor.map q)).inv ≫
              simplicialOvercategoryPostcomp (SSet.opFunctor.map q) (SSet.opFunctor.map p) := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
            simplicialOvercategoryIsoShared_postcomp]
        rw [hOver]
        simp only [Category.assoc]

/-- For a coCartesian fibration `p : C ⟶ D` and any diagram `q : K ⟶ C`, the induced map
`C_{q/} ⟶ D_{(q ≫ p)/}` is a coCartesian fibration. -/
theorem IsCocartesianFibration.isCocartesianFibration_simplicialUndercategoryPostcomp
    {K C D : SSet.{u}} {p : C ⟶ D} (hp : IsCocartesianFibration p) (q : K ⟶ C) :
    IsCocartesianFibration (simplicialUndercategoryPostcomp q p) := by
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) := hp
  have hOver : IsCartesianFibration
      (simplicialOvercategoryPostcomp (SSet.opFunctor.map q) (SSet.opFunctor.map p)) :=
    hpOp.isCartesianFibration_simplicialOvercategoryPostcomp (SSet.opFunctor.map q)
  let eR : simplicialOvercategory (SSet.opFunctor.map (q ≫ p)) ≅
      simplicialOvercategory (SSet.opFunctor.map q ≫ SSet.opFunctor.map p) :=
    eqToIso (congrArg simplicialOvercategory (SSet.opFunctor.map_comp q p))
  have hsq : SSet.opFunctor.map (simplicialUndercategoryPostcomp q p) ≫
      ((simplicialUndercategoryOpIso (q ≫ p)).hom ≫ eR.hom) =
      (simplicialUndercategoryOpIso q).hom ≫
        simplicialOvercategoryPostcomp (SSet.opFunctor.map q) (SSet.opFunctor.map p) := by
    rw [← Category.assoc, simplicialUndercategoryOpIso_postcomp, Category.assoc, Category.assoc]
    have hcancel : (eqToIso (congrArg simplicialOvercategory
        (SSet.opFunctor.map_comp q p).symm)).hom ≫ eR.hom = 𝟙 _ := by
      dsimp only [eR]; simp
    rw [hcancel, Category.comp_id]
  exact isCartesianFibration_of_isPullback
    (IsPullback.of_horiz_isIso (fst := (simplicialUndercategoryOpIso q).hom)
      (g := (simplicialUndercategoryOpIso (q ≫ p)).hom ≫ eR.hom) ⟨hsq.symm⟩) hOver

/-- Every coCartesian fibration over a quasicategory is a quasicategory isofibration. -/
theorem IsCocartesianFibration.quasicategoryIsofibrations {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCocartesianFibration p) : SSet.quasicategoryIsofibrations p := by
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) := hp
  have : S.op.Quasicategory := quasicategory_op
  have hcfOp : SSet.categoricalFibrations (SSet.opFunctor.map p) := hpOp.categoricalFibrations
  have hcf : SSet.categoricalFibrations p := (categoricalFibrations_op_iff' p).1 hcfOp
  exact (SSet.categoricalFibrations_iff_quasicategoryIsofibrations p).1 hcf

/-- Every pullback of a coCartesian fibration is a coCartesian fibration. -/
private theorem isCocartesianFibration_of_isPullback {X' X S' S : SSet.{u}}
    {fst : X' ⟶ X} {snd : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (pb : IsPullback fst snd p g) (hp : IsCocartesianFibration p) :
    IsCocartesianFibration snd :=
  isCartesianFibration_of_isPullback (SSet.opEquivalence.{u}.functor.map_isPullback pb) hp

/-- The left inclusion `X ⟶ X ⋆ Y` into a simplicial join is a monomorphism. -/
private theorem mono_simplicialJoinInl (X Y : SSet.{u}) : Mono (simplicialJoinInl X Y) := by
  let E : SSet.{u} := (⊥ : Subcomplex Y)
  have hE : IsInitial E := Subcomplex.isInitialBot
  let j : E ⟶ Y := (⊥ : Subcomplex Y).ι
  have : Mono j := inferInstance
  have : Mono (simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) := simplicialJoin_map_mono (𝟙 X) j
  have h : simplicialJoinInl X Y =
      (simplicialJoinRightUnitIso hE X).hom ≫ simplicialJoinBifunctor.map (𝟙 X ×ₘ j) := by
    rw [simplicialJoinRightUnitIso_hom, simplicialJoinInl_naturality, Category.id_comp]
  rw [h]
  exact mono_comp _ _

/-! ### Section 2: HTT Proposition 4.3.1.6 -/

/-- **HTT Proposition 4.3.1.6** (for `SSet.categoricalEquivalences`). Given a commutative square
`p ≫ g = f ≫ p'` of ∞-categories whose vertical arrows are inner fibrations and whose horizontal
arrows are categorical equivalences, a cone `q : K ⋆ Δ[0] ⟶ C` is a `p`-colimit diagram if and
only if `q ≫ f` is a `p'`-colimit diagram. -/
theorem trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_categoricalEquivalences
    {K C D C' D' : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory] [D'.Quasicategory]
    {p : C ⟶ D} {p' : C' ⟶ D'} {f : C ⟶ C'} {g : D ⟶ D'} (w : p ≫ g = f ≫ p')
    [InnerFibration p] [InnerFibration p']
    (hf : SSet.categoricalEquivalences f) (hg : SSet.categoricalEquivalences g)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) q p) ↔
      trivialKanFibrations
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) (q ≫ f) p') := by
  let i := simplicialJoinInl K (Δ[0] : SSet.{u})
  let : Mono i := mono_simplicialJoinInl K (Δ[0] : SSet.{u})
  let q₀ := i ≫ q
  let comp₁ := simplicialUndercategoryRelativeComparison i q p
  let comp₂ := simplicialUndercategoryRelativeComparison i (q ≫ f) p'
  let topMap : simplicialUndercategory q ⟶ simplicialUndercategory (q ≫ f) :=
    simplicialUndercategoryChange (r := q ≫ f) q (𝟙 _) f (Category.id_comp _)
  let leftMap : simplicialUndercategory q₀ ⟶ simplicialUndercategory (i ≫ q ≫ f) :=
    simplicialUndercategoryChange (r := i ≫ q ≫ f) q₀ (𝟙 K) f (by simp [q₀])
  let rightMap : simplicialUndercategory (q ≫ p) ⟶ simplicialUndercategory ((q ≫ f) ≫ p') :=
    simplicialUndercategoryChange (r := (q ≫ f) ≫ p') (q ≫ p) (𝟙 _) g (by simp [w])
  let baseMap : simplicialUndercategory (i ≫ q ≫ p) ⟶ simplicialUndercategory (i ≫ (q ≫ f) ≫ p') :=
    simplicialUndercategoryChange (r := i ≫ (q ≫ f) ≫ p') (i ≫ q ≫ p) (𝟙 K) g (by simp [w])
  have hleft : simplicialUndercategoryChange (r := i ≫ q ≫ p) q₀ (𝟙 K) p (by simp [q₀]) ≫
      baseMap =
      leftMap ≫ simplicialUndercategoryChange (r := i ≫ (q ≫ f) ≫ p') (i ≫ q ≫ f) (𝟙 K) p'
        (by simp) :=
    (undercategoryChange_comp' _ _ _ _ _ _ _).trans
      ((undercategoryChange_congr' rfl w).trans (undercategoryChange_comp' _ _ _ _ _ _ _).symm)
  have hright : simplicialUndercategoryChange (r := i ≫ q ≫ p) (q ≫ p) i (𝟙 D) (by simp) ≫
      baseMap =
      rightMap ≫ simplicialUndercategoryChange (r := i ≫ (q ≫ f) ≫ p') ((q ≫ f) ≫ p') i (𝟙 D')
        (by simp) :=
    (undercategoryChange_comp' _ _ _ _ _ _ _).trans
      ((undercategoryChange_congr' ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (undercategoryChange_comp' _ _ _ _ _ _ _).symm)
  let botMap : relativeSimplicialUndercategory i q p ⟶
      relativeSimplicialUndercategory i (q ≫ f) p' :=
    pullback.map _ _ _ _ leftMap rightMap baseMap hleft hright
  have hsq : comp₁ ≫ botMap = topMap ≫ comp₂ := by
    apply pullback.hom_ext
    · calc (comp₁ ≫ botMap) ≫ pullback.fst _ _
          = comp₁ ≫ (botMap ≫ pullback.fst _ _) := Category.assoc _ _ _
        _ = comp₁ ≫ (pullback.fst _ _ ≫ leftMap) :=
            congrArg (comp₁ ≫ ·) (pullback.lift_fst _ _ _)
        _ = (comp₁ ≫ pullback.fst _ _) ≫ leftMap := (Category.assoc _ _ _).symm
        _ = simplicialUndercategoryChange (r := q₀) q i (𝟙 C) (by simp [q₀]) ≫ leftMap :=
            congrArg (· ≫ leftMap) (simplicialUndercategoryRelativeComparison_fst i q p)
        _ = topMap ≫ simplicialUndercategoryChange (r := i ≫ q ≫ f) (q ≫ f) i (𝟙 C') (by simp) :=
            (undercategoryChange_comp' _ _ _ _ _ _ _).trans
              ((undercategoryChange_congr' ((Category.id_comp _).trans (Category.comp_id _).symm)
                ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
                (undercategoryChange_comp' _ _ _ _ _ _ _).symm)
        _ = topMap ≫ (comp₂ ≫ pullback.fst _ _) :=
            congrArg (topMap ≫ ·) (simplicialUndercategoryRelativeComparison_fst i (q ≫ f) p').symm
        _ = (topMap ≫ comp₂) ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
    · calc (comp₁ ≫ botMap) ≫ pullback.snd _ _
          = comp₁ ≫ (botMap ≫ pullback.snd _ _) := Category.assoc _ _ _
        _ = comp₁ ≫ (pullback.snd _ _ ≫ rightMap) :=
            congrArg (comp₁ ≫ ·) (pullback.lift_snd _ _ _)
        _ = (comp₁ ≫ pullback.snd _ _) ≫ rightMap := (Category.assoc _ _ _).symm
        _ = simplicialUndercategoryChange (r := q ≫ p) q (𝟙 _) p (by simp) ≫ rightMap :=
            congrArg (· ≫ rightMap) (simplicialUndercategoryRelativeComparison_snd i q p)
        _ = topMap ≫ simplicialUndercategoryChange (r := (q ≫ f) ≫ p') (q ≫ f) (𝟙 _) p' (by simp) :=
            (undercategoryChange_comp' _ _ _ _ _ _ _).trans
              ((undercategoryChange_congr' rfl w).trans
                (undercategoryChange_comp' _ _ _ _ _ _ _).symm)
        _ = topMap ≫ (comp₂ ≫ pullback.snd _ _) :=
            congrArg (topMap ≫ ·) (simplicialUndercategoryRelativeComparison_snd i (q ≫ f) p').symm
        _ = (topMap ≫ comp₂) ≫ pullback.snd _ _ := (Category.assoc _ _ _).symm
  -- All four slice postcomposition maps are categorical equivalences (HTT 1.2.9.3).
  have htop_eq : SSet.categoricalEquivalences topMap :=
    categoricalEquivalences_simplicialUndercategoryChange q f hf
  have hleft_eq : SSet.categoricalEquivalences leftMap := by
    have h1 := categoricalEquivalences_simplicialUndercategoryChange q₀ f hf
    have heq : q₀ ≫ f = i ≫ q ≫ f := Category.assoc i q f
    have hIso : ∀ {r : K ⟶ C'} (hr : q₀ ≫ f = r) (hw : 𝟙 K ≫ q₀ ≫ f = r),
        simplicialUndercategoryChange (r := q₀ ≫ f) q₀ (𝟙 K) f (Category.id_comp _) ≫
          (eqToIso (congrArg simplicialUndercategory hr)).hom =
          simplicialUndercategoryChange (r := r) q₀ (𝟙 K) f hw := by
      rintro _ rfl hw; exact Category.comp_id _
    have hcomp : leftMap = simplicialUndercategoryChange (r := q₀ ≫ f) q₀ (𝟙 K) f
        (Category.id_comp _) ≫ (eqToIso (congrArg simplicialUndercategory heq)).hom :=
      (hIso heq _).symm
    rw [hcomp]
    exact SSet.categoricalEquivalences.comp_mem _ _ h1 (MorphismProperty.of_isIso _ _)
  have hright_eq : SSet.categoricalEquivalences rightMap := by
    have h1 := categoricalEquivalences_simplicialUndercategoryChange (q ≫ p) g hg
    have heq : (q ≫ p) ≫ g = (q ≫ f) ≫ p' := by rw [Category.assoc, w, ← Category.assoc]
    have hIso : ∀ {r : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D'} (hr : (q ≫ p) ≫ g = r)
        (hw : 𝟙 _ ≫ (q ≫ p) ≫ g = r),
        simplicialUndercategoryChange (r := (q ≫ p) ≫ g) (q ≫ p) (𝟙 _) g (Category.id_comp _) ≫
          (eqToIso (congrArg simplicialUndercategory hr)).hom =
          simplicialUndercategoryChange (r := r) (q ≫ p) (𝟙 _) g hw := by
      rintro _ rfl hw; exact Category.comp_id _
    have hcomp : rightMap = simplicialUndercategoryChange (r := (q ≫ p) ≫ g) (q ≫ p) (𝟙 _) g
        (Category.id_comp _) ≫ (eqToIso (congrArg simplicialUndercategory heq)).hom :=
      (hIso heq _).symm
    rw [hcomp]
    exact SSet.categoricalEquivalences.comp_mem _ _ h1 (MorphismProperty.of_isIso _ _)
  have hbase_eq : SSet.categoricalEquivalences baseMap := by
    have h1 := categoricalEquivalences_simplicialUndercategoryChange (i ≫ q ≫ p) g hg
    have heq : (i ≫ q ≫ p) ≫ g = i ≫ (q ≫ f) ≫ p' := by
      rw [Category.assoc, Category.assoc, w, Category.assoc]
    have hIso : ∀ {r : K ⟶ D'} (hr : (i ≫ q ≫ p) ≫ g = r) (hw : 𝟙 K ≫ (i ≫ q ≫ p) ≫ g = r),
        simplicialUndercategoryChange (r := (i ≫ q ≫ p) ≫ g) (i ≫ q ≫ p) (𝟙 K) g
          (Category.id_comp _) ≫ (eqToIso (congrArg simplicialUndercategory hr)).hom =
          simplicialUndercategoryChange (r := r) (i ≫ q ≫ p) (𝟙 K) g hw := by
      rintro _ rfl hw; exact Category.comp_id _
    have hcomp : baseMap = simplicialUndercategoryChange (r := (i ≫ q ≫ p) ≫ g) (i ≫ q ≫ p)
        (𝟙 K) g (Category.id_comp _) ≫ (eqToIso (congrArg simplicialUndercategory heq)).hom :=
      (hIso heq _).symm
    rw [hcomp]
    exact SSet.categoricalEquivalences.comp_mem _ _ h1 (MorphismProperty.of_isIso _ _)
  -- The right legs of both pullbacks are left fibrations, hence isofibrations.
  have hRightIso₁ : SSet.quasicategoryIsofibrations
      (simplicialUndercategoryChange (r := i ≫ q ≫ p) (q ≫ p) i (𝟙 D) (by simp)) :=
    quasicategoryIsofibrations_of_isLeftFibration (isLeftFibration_simplicialUndercategoryRestrict i (q ≫ p))
  have hRightIso₂ : SSet.quasicategoryIsofibrations
      (simplicialUndercategoryChange (r := i ≫ (q ≫ f) ≫ p') ((q ≫ f) ≫ p') i (𝟙 D') (by simp)) :=
    quasicategoryIsofibrations_of_isLeftFibration
      (isLeftFibration_simplicialUndercategoryRestrict i ((q ≫ f) ≫ p'))
  -- Quasicategory instances for the cospans and pullbacks.
  have : (simplicialUndercategory q₀).Quasicategory := quasicategory_simplicialUndercategory q₀
  have : (simplicialUndercategory (i ≫ q ≫ p)).Quasicategory :=
    quasicategory_simplicialUndercategory (i ≫ q ≫ p)
  have : (simplicialUndercategory (i ≫ q ≫ f)).Quasicategory :=
    quasicategory_simplicialUndercategory (i ≫ q ≫ f)
  have : (simplicialUndercategory (i ≫ (q ≫ f) ≫ p')).Quasicategory :=
    quasicategory_simplicialUndercategory (i ≫ (q ≫ f) ≫ p')
  have hbot_eq : SSet.categoricalEquivalences botMap :=
    categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
      hRightIso₁ hRightIso₂ hleft hright hleft_eq hbase_eq hright_eq
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  -- Both relative comparisons are left fibrations over quasicategories.
  have hInner₁ : InnerFibration
      (simplicialUndercategoryChange (r := i ≫ q ≫ p) (q ≫ p) i (𝟙 D) (by simp)) :=
    ((SSet.quasicategoryIsofibrations_iff _).1 hRightIso₁).1
  have hInner₂ : InnerFibration
      (simplicialUndercategoryChange (r := i ≫ (q ≫ f) ≫ p') ((q ≫ f) ≫ p') i (𝟙 D') (by simp)) :=
    ((SSet.quasicategoryIsofibrations_iff _).1 hRightIso₂).1
  have : InnerFibration (pullback.fst
      (simplicialUndercategoryChange (r := i ≫ q ≫ p) q₀ (𝟙 K) p (by simp [q₀]))
      (simplicialUndercategoryChange (r := i ≫ q ≫ p) (q ≫ p) i (𝟙 D) (by simp))) :=
    innerFibration_of_isPullback' (IsPullback.of_hasPullback _ _).flip hInner₁
  have : InnerFibration (pullback.fst
      (simplicialUndercategoryChange (r := i ≫ (q ≫ f) ≫ p') (i ≫ q ≫ f) (𝟙 K) p' (by simp))
      (simplicialUndercategoryChange (r := i ≫ (q ≫ f) ≫ p') ((q ≫ f) ≫ p') i (𝟙 D') (by simp))) :=
    innerFibration_of_isPullback' (IsPullback.of_hasPullback _ _).flip hInner₂
  have : (relativeSimplicialUndercategory i q p).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.fst _ _)
  have : (relativeSimplicialUndercategory i (q ≫ f) p').Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.fst _ _)
  exact trivialKanFibrations_iff_of_square_categoricalEquivalences hsq
    (isLeftFibration_simplicialUndercategoryRelativeComparison i q p)
    (isLeftFibration_simplicialUndercategoryRelativeComparison i (q ≫ f) p')
    htop_eq hbot_eq

/-- **HTT Proposition 4.3.1.6** (in the Book's `SimplicialMap.IsCategoricalEquivalence`
formulation). -/
theorem trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCategoricalEquivalence
    {K C D C' D' : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory] [D'.Quasicategory]
    {p : C ⟶ D} {p' : C' ⟶ D'} {f : C ⟶ C'} {g : D ⟶ D'} (w : p ≫ g = f ≫ p')
    [InnerFibration p] [InnerFibration p']
    (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hg : SimplicialMap.IsCategoricalEquivalence g)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) q p) ↔
      trivialKanFibrations
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl K Δ[0]) (q ≫ f) p') :=
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_categoricalEquivalences
    w hf.categoricalEquivalences hg.categoricalEquivalences q

/-! ### Section 3: HTT Proposition 4.3.1.7 -/

/-- For any map `i : A ⟶ B` of simplicial sets, the induced cone map
`i ⋆ 𝟙 Δ[0] : A ⋆ Δ[0] ⟶ B ⋆ Δ[0]` is cofinal (it preserves the final cone point). -/
theorem isCofinal_simplicialJoin_map_id_point {A B : SSet.{u}} (i : A ⟶ B) :
    IsCofinal (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u}))) := by
  have hA : IsCofinal (simplicialJoinInr A (Δ[0] : SSet.{u})) :=
    isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point A))
  have hB : IsCofinal (simplicialJoinInr B (Δ[0] : SSet.{u})) :=
    isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
      (LeanFormalizations.Quasicategories.rightAnodyneExtensions_simplicialJoinInr_point B))
  have hcomp : simplicialJoinInr A (Δ[0] : SSet.{u}) ≫
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      simplicialJoinInr B (Δ[0] : SSet.{u}) := by
    rw [simplicialJoinInr_naturality, Category.id_comp]
  exact (isCofinal_comp_iff hA _).1 (hcomp.symm ▸ hB)

/-- **HTT Proposition 4.3.1.7**. Let `p : C ⟶ D` be an inner fibration of ∞-categories,
`i : A ⟶ B` a cofinal map, and `q : B ⋆ Δ[0] ⟶ C` a diagram. Then `q` is a `p`-colimit diagram
if and only if `(i ⋆ 𝟙 Δ[0]) ≫ q` is a `p`-colimit diagram. -/
theorem trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal
    {A B C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : C ⟶ D) [InnerFibration p] {i : A ⟶ B} (hi : IsCofinal i)
    (q : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ C) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison (simplicialJoinInl B Δ[0]) q p) ↔
      trivialKanFibrations
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl A Δ[0])
          (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q) p) := by
  let inlA := simplicialJoinInl A (Δ[0] : SSet.{u})
  let inlB := simplicialJoinInl B (Δ[0] : SSet.{u})
  let : Mono inlA := mono_simplicialJoinInl A (Δ[0] : SSet.{u})
  let : Mono inlB := mono_simplicialJoinInl B (Δ[0] : SSet.{u})
  let iCone := simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u}))
  have hiCone : IsCofinal iCone := isCofinal_simplicialJoin_map_id_point i
  have hnat_inl : inlA ≫ iCone = i ≫ inlB := simplicialJoinInl_naturality i (𝟙 Δ[0])
  let q' := iCone ≫ q
  let comp₁ := simplicialUndercategoryRelativeComparison inlB q p
  let comp₂ := simplicialUndercategoryRelativeComparison inlA q' p
  let topMap : simplicialUndercategory q ⟶ simplicialUndercategory q' :=
    simplicialUndercategoryChange (r := q') q iCone (𝟙 C) (by simp [q'])
  let leftMap : simplicialUndercategory (inlB ≫ q) ⟶ simplicialUndercategory (inlA ≫ q') :=
    simplicialUndercategoryChange (r := inlA ≫ q') (inlB ≫ q) i (𝟙 C)
      (by simp [q', ← Category.assoc, hnat_inl])
  let rightMap : simplicialUndercategory (q ≫ p) ⟶ simplicialUndercategory (q' ≫ p) :=
    simplicialUndercategoryChange (r := q' ≫ p) (q ≫ p) iCone (𝟙 D) (by simp [q'])
  let baseMap : simplicialUndercategory (inlB ≫ q ≫ p) ⟶
      simplicialUndercategory (inlA ≫ q' ≫ p) :=
    simplicialUndercategoryChange (r := inlA ≫ q' ≫ p) (inlB ≫ q ≫ p) i (𝟙 D)
      (by simp [q', ← Category.assoc, hnat_inl])
  have hleft : simplicialUndercategoryChange (r := inlB ≫ q ≫ p) (inlB ≫ q) (𝟙 B) p (by simp) ≫
      baseMap =
      leftMap ≫ simplicialUndercategoryChange (r := inlA ≫ q' ≫ p) (inlA ≫ q') (𝟙 A) p (by simp) :=
    (undercategoryChange_comp' _ _ _ _ _ _ _).trans
      ((undercategoryChange_congr' ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
        (undercategoryChange_comp' _ _ _ _ _ _ _).symm)
  have hright : simplicialUndercategoryChange (r := inlB ≫ q ≫ p) (q ≫ p) inlB (𝟙 D) (by simp) ≫
      baseMap =
      rightMap ≫ simplicialUndercategoryChange (r := inlA ≫ q' ≫ p) (q' ≫ p) inlA (𝟙 D) (by simp) :=
    (undercategoryChange_comp' _ _ _ _ _ _ _).trans
      ((undercategoryChange_congr' hnat_inl.symm rfl).trans
        (undercategoryChange_comp' _ _ _ _ _ _ _).symm)
  let botMap : relativeSimplicialUndercategory inlB q p ⟶
      relativeSimplicialUndercategory inlA q' p :=
    pullback.map _ _ _ _ leftMap rightMap baseMap hleft hright
  have hsq : comp₁ ≫ botMap = topMap ≫ comp₂ := by
    apply pullback.hom_ext
    · calc (comp₁ ≫ botMap) ≫ pullback.fst _ _
          = comp₁ ≫ (botMap ≫ pullback.fst _ _) := Category.assoc _ _ _
        _ = comp₁ ≫ (pullback.fst _ _ ≫ leftMap) :=
            congrArg (comp₁ ≫ ·) (pullback.lift_fst _ _ _)
        _ = (comp₁ ≫ pullback.fst _ _) ≫ leftMap := (Category.assoc _ _ _).symm
        _ = simplicialUndercategoryChange (r := inlB ≫ q) q inlB (𝟙 C) (by simp) ≫ leftMap :=
            congrArg (· ≫ leftMap) (simplicialUndercategoryRelativeComparison_fst inlB q p)
        _ = topMap ≫ simplicialUndercategoryChange (r := inlA ≫ q') q' inlA (𝟙 C) (by simp) :=
            (undercategoryChange_comp' _ _ _ _ _ _ _).trans
              ((undercategoryChange_congr' hnat_inl.symm rfl).trans
                (undercategoryChange_comp' _ _ _ _ _ _ _).symm)
        _ = topMap ≫ (comp₂ ≫ pullback.fst _ _) :=
            congrArg (topMap ≫ ·) (simplicialUndercategoryRelativeComparison_fst inlA q' p).symm
        _ = (topMap ≫ comp₂) ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
    · calc (comp₁ ≫ botMap) ≫ pullback.snd _ _
          = comp₁ ≫ (botMap ≫ pullback.snd _ _) := Category.assoc _ _ _
        _ = comp₁ ≫ (pullback.snd _ _ ≫ rightMap) :=
            congrArg (comp₁ ≫ ·) (pullback.lift_snd _ _ _)
        _ = (comp₁ ≫ pullback.snd _ _) ≫ rightMap := (Category.assoc _ _ _).symm
        _ = simplicialUndercategoryChange (r := q ≫ p) q (𝟙 _) p (by simp) ≫ rightMap :=
            congrArg (· ≫ rightMap) (simplicialUndercategoryRelativeComparison_snd inlB q p)
        _ = topMap ≫ simplicialUndercategoryChange (r := q' ≫ p) q' (𝟙 _) p (by simp) :=
            (undercategoryChange_comp' _ _ _ _ _ _ _).trans
              ((undercategoryChange_congr' ((Category.comp_id _).trans (Category.id_comp _).symm)
                ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
                (undercategoryChange_comp' _ _ _ _ _ _ _).symm)
        _ = topMap ≫ (comp₂ ≫ pullback.snd _ _) :=
            congrArg (topMap ≫ ·) (simplicialUndercategoryRelativeComparison_snd inlA q' p).symm
        _ = (topMap ≫ comp₂) ≫ pullback.snd _ _ := (Category.assoc _ _ _).symm
  -- All four restriction maps are categorical equivalences by HTT 4.1.1.8 (1) ⇒ (2).
  have htop_eq : SSet.categoricalEquivalences topMap :=
    hiCone.categoricalEquivalences_simplicialUndercategoryRestrict q
  have hleft_eq : SSet.categoricalEquivalences leftMap := by
    have h1 := hi.categoricalEquivalences_simplicialUndercategoryRestrict (inlB ≫ q)
    have heq : i ≫ inlB ≫ q = inlA ≫ q' := by rw [← Category.assoc, ← hnat_inl, Category.assoc]
    have hIso : ∀ {r : A ⟶ C} (hr : i ≫ inlB ≫ q = r) (hw : i ≫ (inlB ≫ q) ≫ 𝟙 C = r),
        simplicialUndercategoryChange (r := i ≫ inlB ≫ q) (inlB ≫ q) i (𝟙 C) (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hr)).hom =
          simplicialUndercategoryChange (r := r) (inlB ≫ q) i (𝟙 C) hw := by
      rintro _ rfl hw; exact Category.comp_id _
    have hcomp : leftMap = simplicialUndercategoryChange (r := i ≫ inlB ≫ q) (inlB ≫ q) i (𝟙 C)
        (by simp) ≫ (eqToIso (congrArg simplicialUndercategory heq)).hom :=
      (hIso heq _).symm
    rw [hcomp]
    exact SSet.categoricalEquivalences.comp_mem _ _ h1 (MorphismProperty.of_isIso _ _)
  have hright_eq : SSet.categoricalEquivalences rightMap := by
    have h1 := hiCone.categoricalEquivalences_simplicialUndercategoryRestrict (q ≫ p)
    have heq : iCone ≫ q ≫ p = q' ≫ p := (Category.assoc iCone q p).symm
    have hIso : ∀ {r : simplicialJoin A (Δ[0] : SSet.{u}) ⟶ D} (hr : iCone ≫ q ≫ p = r)
        (hw : iCone ≫ (q ≫ p) ≫ 𝟙 D = r),
        simplicialUndercategoryChange (r := iCone ≫ q ≫ p) (q ≫ p) iCone (𝟙 D) (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hr)).hom =
          simplicialUndercategoryChange (r := r) (q ≫ p) iCone (𝟙 D) hw := by
      rintro _ rfl hw; exact Category.comp_id _
    have hcomp : rightMap = simplicialUndercategoryChange (r := iCone ≫ q ≫ p) (q ≫ p) iCone (𝟙 D)
        (by simp) ≫ (eqToIso (congrArg simplicialUndercategory heq)).hom :=
      (hIso heq _).symm
    rw [hcomp]
    exact SSet.categoricalEquivalences.comp_mem _ _ h1 (MorphismProperty.of_isIso _ _)
  have hbase_eq : SSet.categoricalEquivalences baseMap := by
    have h1 := hi.categoricalEquivalences_simplicialUndercategoryRestrict (inlB ≫ q ≫ p)
    have heq : i ≫ inlB ≫ q ≫ p = inlA ≫ q' ≫ p := by
      rw [← Category.assoc, ← hnat_inl, Category.assoc, Category.assoc]
    have hIso : ∀ {r : A ⟶ D} (hr : i ≫ inlB ≫ q ≫ p = r)
        (hw : i ≫ (inlB ≫ q ≫ p) ≫ 𝟙 D = r),
        simplicialUndercategoryChange (r := i ≫ inlB ≫ q ≫ p) (inlB ≫ q ≫ p) i (𝟙 D) (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hr)).hom =
          simplicialUndercategoryChange (r := r) (inlB ≫ q ≫ p) i (𝟙 D) hw := by
      rintro _ rfl hw; exact Category.comp_id _
    have hcomp : baseMap = simplicialUndercategoryChange (r := i ≫ inlB ≫ q ≫ p) (inlB ≫ q ≫ p)
        i (𝟙 D) (by simp) ≫ (eqToIso (congrArg simplicialUndercategory heq)).hom :=
      (hIso heq _).symm
    rw [hcomp]
    exact SSet.categoricalEquivalences.comp_mem _ _ h1 (MorphismProperty.of_isIso _ _)
  have hRightIso₁ : SSet.quasicategoryIsofibrations
      (simplicialUndercategoryChange (r := inlB ≫ q ≫ p) (q ≫ p) inlB (𝟙 D) (by simp)) :=
    quasicategoryIsofibrations_of_isLeftFibration (isLeftFibration_simplicialUndercategoryRestrict inlB (q ≫ p))
  have hRightIso₂ : SSet.quasicategoryIsofibrations
      (simplicialUndercategoryChange (r := inlA ≫ q' ≫ p) (q' ≫ p) inlA (𝟙 D) (by simp)) :=
    quasicategoryIsofibrations_of_isLeftFibration (isLeftFibration_simplicialUndercategoryRestrict inlA (q' ≫ p))
  have : (simplicialUndercategory (inlB ≫ q)).Quasicategory :=
    quasicategory_simplicialUndercategory (inlB ≫ q)
  have : (simplicialUndercategory (inlB ≫ q ≫ p)).Quasicategory :=
    quasicategory_simplicialUndercategory (inlB ≫ q ≫ p)
  have : (simplicialUndercategory (inlA ≫ q')).Quasicategory :=
    quasicategory_simplicialUndercategory (inlA ≫ q')
  have : (simplicialUndercategory (inlA ≫ q' ≫ p)).Quasicategory :=
    quasicategory_simplicialUndercategory (inlA ≫ q' ≫ p)
  have hbot_eq : SSet.categoricalEquivalences botMap :=
    categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
      hRightIso₁ hRightIso₂ hleft hright hleft_eq hbase_eq hright_eq
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hInner₁ : InnerFibration
      (simplicialUndercategoryChange (r := inlB ≫ q ≫ p) (q ≫ p) inlB (𝟙 D) (by simp)) :=
    ((SSet.quasicategoryIsofibrations_iff _).1 hRightIso₁).1
  have hInner₂ : InnerFibration
      (simplicialUndercategoryChange (r := inlA ≫ q' ≫ p) (q' ≫ p) inlA (𝟙 D) (by simp)) :=
    ((SSet.quasicategoryIsofibrations_iff _).1 hRightIso₂).1
  have : InnerFibration (pullback.fst
      (simplicialUndercategoryChange (r := inlB ≫ q ≫ p) (inlB ≫ q) (𝟙 B) p (by simp))
      (simplicialUndercategoryChange (r := inlB ≫ q ≫ p) (q ≫ p) inlB (𝟙 D) (by simp))) :=
    innerFibration_of_isPullback' (IsPullback.of_hasPullback _ _).flip hInner₁
  have : InnerFibration (pullback.fst
      (simplicialUndercategoryChange (r := inlA ≫ q' ≫ p) (inlA ≫ q') (𝟙 A) p (by simp))
      (simplicialUndercategoryChange (r := inlA ≫ q' ≫ p) (q' ≫ p) inlA (𝟙 D) (by simp))) :=
    innerFibration_of_isPullback' (IsPullback.of_hasPullback _ _).flip hInner₂
  have : (relativeSimplicialUndercategory inlB q p).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.fst _ _)
  have : (relativeSimplicialUndercategory inlA q' p).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.fst _ _)
  exact trivialKanFibrations_iff_of_square_categoricalEquivalences hsq
    (isLeftFibration_simplicialUndercategoryRelativeComparison inlB q p)
    (isLeftFibration_simplicialUndercategoryRelativeComparison inlA q' p)
    htop_eq hbot_eq

/-! ### Section 4: Right-anodyne joins, coherent-isomorphism invariance, and HTT Proposition 4.3.1.8 -/

/-- Joining on the left with any simplicial set preserves right-anodyne maps. -/
theorem isRightAnodyne_simplicialJoin_map_id {A U V : SSet.{u}} {k : U ⟶ V}
    (hk : IsRightAnodyne k) :
    IsRightAnodyne (simplicialJoinBifunctor.map (𝟙 A ×ₘ k)) := by
  let E : SSet.{u} := (⊥ : A.Subcomplex)
  let j : E ⟶ A := (⊥ : A.Subcomplex).ι
  let : Mono j := inferInstanceAs (Mono (⊥ : A.Subcomplex).ι)
  let Q := pushout (simplicialJoinBifunctor.map (j ×ₘ 𝟙 U)) (simplicialJoinBifunctor.map (𝟙 E ×ₘ k))
  let v : Q ⟶ simplicialJoin A V :=
    pushout.desc (simplicialJoinBifunctor.map (𝟙 A ×ₘ k)) (simplicialJoinBifunctor.map (j ×ₘ 𝟙 V))
      (by
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
          prod_comp, prod_comp, Category.comp_id, Category.id_comp, Category.id_comp,
          Category.comp_id])
  -- Step 1: `pushout.inl : A ⋆ U ⟶ Q` is a pushout of `𝟙 E ⋆ k ≅ k`, hence right anodyne.
  have hEk : IsRightAnodyne (simplicialJoinBifunctor.map (𝟙 E ×ₘ k)) := by
    let eU := simplicialJoinLeftUnitIso (Subcomplex.isInitialBot (X := A)) U
    let eV := simplicialJoinLeftUnitIso (Subcomplex.isInitialBot (X := A)) V
    have hsq : k ≫ eV.hom = eU.hom ≫ simplicialJoinBifunctor.map (𝟙 E ×ₘ k) := by
      dsimp only [eU, eV]
      rw [simplicialJoinLeftUnitIso_hom, simplicialJoinLeftUnitIso_hom,
        simplicialJoinInr_naturality]
    intro X Y r hr
    exact (HasLiftingProperty.iff_of_arrow_iso_left (Arrow.isoMk eU eV hsq.symm) r).1 (hk r hr)
  have hinl : IsRightAnodyne (pushout.inl (simplicialJoinBifunctor.map (j ×ₘ 𝟙 U))
      (simplicialJoinBifunctor.map (𝟙 E ×ₘ k))) := by
    intro X Y r hr
    have : HasLiftingProperty (simplicialJoinBifunctor.map (𝟙 E ×ₘ k)) r := hEk r hr
    constructor
    intro f g sq
    have sq' : CommSq (simplicialJoinBifunctor.map (j ×ₘ 𝟙 U) ≫ f)
        (simplicialJoinBifunctor.map (𝟙 E ×ₘ k)) r (pushout.inr _ _ ≫ g) := by
      refine ⟨?_⟩
      rw [Category.assoc, sq.w, ← Category.assoc, pushout.condition, Category.assoc]
    refine ⟨⟨{
      l := pushout.desc f sq'.lift sq'.fac_left.symm
      fac_left := pushout.inl_desc _ _ _
      fac_right := by
        apply pushout.hom_ext
        · rw [pushout.inl_desc_assoc, sq.w]
        · rw [pushout.inr_desc_assoc, sq'.fac_right]
    }⟩⟩
  -- Step 2: `v.op` is the pushout-join comparison of `k.op` (left anodyne) and `j.op` (mono),
  -- hence left anodyne by HTT 2.1.2.4, so `v` is right anodyne.
  have hv : IsRightAnodyne v := by
    rw [isRightAnodyne_iff_op_isLeftAnodyne]
    have hkOp : IsLeftAnodyne (SSet.opFunctor.map k) :=
      (isRightAnodyne_iff_op_isLeftAnodyne k).1 hk
    have : Mono (SSet.opFunctor.map j) :=
      inferInstanceAs (Mono (SSet.opEquivalence.{u}.functor.map j))
    let fL := simplicialJoinBifunctor.map (j ×ₘ 𝟙 U)
    let fR := simplicialJoinBifunctor.map (𝟙 E ×ₘ k)
    have hpoOp : IsPushout (SSet.opFunctor.map fR) (SSet.opFunctor.map fL)
        (SSet.opFunctor.map (pushout.inr fL fR)) (SSet.opFunctor.map (pushout.inl fL fR)) :=
      (SSet.opEquivalence.{u}.functor.map_isPushout (IsPushout.of_hasPushout fL fR)).flip
    let poOp : IsPushout
        (simplicialJoinBifunctor.map (SSet.opFunctor.map k ×ₘ 𝟙 E.op))
        (simplicialJoinBifunctor.map (𝟙 U.op ×ₘ SSet.opFunctor.map j))
        ((joinOpIso E V).inv ≫ SSet.opFunctor.map (pushout.inr fL fR))
        ((joinOpIso A U).inv ≫ SSet.opFunctor.map (pushout.inl fL fR)) := by
      refine hpoOp.of_iso (joinOpIso E U) (joinOpIso E V) (joinOpIso A U) (Iso.refl _) ?_ ?_ ?_ ?_
      · have hn := joinOpIso_naturality (𝟙 E) k
        simpa only [SSet.opFunctor.map_id] using hn
      · have hn := joinOpIso_naturality j (𝟙 U)
        simpa only [SSet.opFunctor.map_id] using hn
      · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
      · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
    have hvComp : IsLeftAnodyne (SSet.opFunctor.map v ≫ (joinOpIso A V).hom) := by
      refine isLeftAnodyne_of_isPushout_leftAnodyne_join (SSet.opFunctor.map k) hkOp
        (SSet.opFunctor.map j) poOp ?_ ?_
      · rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map (pushout.inr fL fR)),
          ← SSet.opFunctor.map_comp, pushout.inr_desc, Iso.inv_comp_eq]
        have hn := joinOpIso_naturality j (𝟙 V)
        simpa only [SSet.opFunctor.map_id] using hn
      · rw [Category.assoc, ← Category.assoc (SSet.opFunctor.map (pushout.inl fL fR)),
          ← SSet.opFunctor.map_comp, pushout.inl_desc, Iso.inv_comp_eq]
        have hn := joinOpIso_naturality (𝟙 A) k
        simpa only [SSet.opFunctor.map_id] using hn
    intro X Y r hr
    exact (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoMk (f := Arrow.mk (SSet.opFunctor.map v))
        (g := Arrow.mk (SSet.opFunctor.map v ≫ (joinOpIso A V).hom))
        (Iso.refl _) (joinOpIso A V)
        (by dsimp only [Arrow.mk_hom, Iso.refl_hom]; rw [Category.id_comp])) r).2 (hvComp r hr)
  -- Step 3: `pushout.inl ≫ v = 𝟙 A ⋆ k`.
  have hcomp : pushout.inl (simplicialJoinBifunctor.map (j ×ₘ 𝟙 U))
      (simplicialJoinBifunctor.map (𝟙 E ×ₘ k)) ≫ v =
      simplicialJoinBifunctor.map (𝟙 A ×ₘ k) :=
    pushout.inl_desc _ _ _
  rw [← hcomp]
  intro X Y r hr
  let : HasLiftingProperty (pushout.inl (simplicialJoinBifunctor.map (j ×ₘ 𝟙 U))
      (simplicialJoinBifunctor.map (𝟙 E ×ₘ k))) r := hinl r hr
  let : HasLiftingProperty v r := hv r hr
  infer_instance

/-- Self-duality `coherentIso.op ≅ coherentIso` fixing every vertex label. -/
private def coherentIsoOpIso : SSet.coherentIso.{u}.op ≅ SSet.coherentIso.{u} := by
  let lbl : SSet.coherentIso.{u}.op _⦋0⦌ → WalkingIso.{u} := fun v ↦ (SSet.opObjEquiv v).obj 0
  let homMap : SSet.coherentIso.{u}.op ⟶ SSet.coherentIso.{u} :=
    (SSet.coherentIso.homEquivVertices _).symm lbl
  let invMap : SSet.coherentIso.{u} ⟶ SSet.coherentIso.{u}.op :=
    SSet.opEquivalence.{u}.unitIso.hom.app SSet.coherentIso.{u} ≫ SSet.opFunctor.map homMap
  have hhom_label : ∀ v : SSet.coherentIso.{u}.op _⦋0⦌,
      ((homMap.app (op ⦋0⦌)) v).obj 0 = lbl v := fun v ↦
    congrFun ((SSet.coherentIso.homEquivVertices _).apply_symm_apply lbl) v
  have hinv_hom : invMap ≫ homMap = 𝟙 SSet.coherentIso.{u} := by
    apply (SSet.coherentIso.homEquivVertices _).injective
    funext v
    rw [SSet.coherentIso.homEquivVertices_comp_apply]
    change (homMap.app (op ⦋0⦌) (invMap.app (op ⦋0⦌) v)).obj 0 = v.obj 0
    rw [hhom_label]
    change (SSet.opObjEquiv ((SSet.opFunctor.map homMap).app (op ⦋0⦌)
      ((SSet.opEquivalence.{u}.unitIso.hom.app SSet.coherentIso.{u}).app (op ⦋0⦌) v))).obj 0 =
      v.obj 0
    have h1 : SSet.opObjEquiv ((SSet.opFunctor.map homMap).app (op ⦋0⦌)
        ((SSet.opEquivalence.{u}.unitIso.hom.app SSet.coherentIso.{u}).app (op ⦋0⦌) v)) =
        homMap.app (op ⦋0⦌) (SSet.opObjEquiv
          ((SSet.opEquivalence.{u}.unitIso.hom.app SSet.coherentIso.{u}).app (op ⦋0⦌) v)) := rfl
    rw [h1, hhom_label]
    rfl
  have hhom_inv : homMap ≫ invMap = 𝟙 SSet.coherentIso.{u}.op := by
    apply SSet.opEquivalence.{u}.functor.map_injective
    apply (cancel_mono (SSet.opEquivalence.{u}.unitIso.inv.app SSet.coherentIso.{u})).1
    apply (SSet.coherentIso.homEquivVertices _).injective
    funext v
    change ((SSet.opEquivalence.{u}.unitIso.inv.app SSet.coherentIso.{u}).app (op ⦋0⦌)
      ((SSet.opFunctor.map (homMap ≫ invMap)).app (op ⦋0⦌) v)).obj 0 =
      ((SSet.opEquivalence.{u}.unitIso.inv.app SSet.coherentIso.{u}).app (op ⦋0⦌)
        ((SSet.opFunctor.map (𝟙 SSet.coherentIso.{u}.op)).app (op ⦋0⦌) v)).obj 0
    have hL : ((SSet.opEquivalence.{u}.unitIso.inv.app SSet.coherentIso.{u}).app (op ⦋0⦌)
        ((SSet.opFunctor.map (homMap ≫ invMap)).app (op ⦋0⦌) v)).obj 0 =
        ((homMap.app (op ⦋0⦌)) (SSet.opObjEquiv
          ((SSet.opEquivalence.{u}.unitIso.hom.app SSet.coherentIso.{u}).app (op ⦋0⦌)
            (homMap.app (op ⦋0⦌) (SSet.opObjEquiv v))))).obj 0 := rfl
    rw [hL, hhom_label]
    change (homMap.app (op ⦋0⦌) (SSet.opObjEquiv v)).obj 0 = _
    rw [hhom_label]
    rfl
  exact { hom := homMap, inv := invMap, hom_inv_id := hhom_inv, inv_hom_id := hinv_hom }

/-- Vertex-swapping automorphism of `coherentIso` exchanging `x₀` and `x₁`. -/
private def coherentIsoSwap : SSet.coherentIso.{u} ≅ SSet.coherentIso.{u} := by
  let swapLabel : SSet.coherentIso.{u} _⦋0⦌ → WalkingIso.{u} := fun v ↦
    WalkingIso.equivBool.symm (!WalkingIso.equivBool (v.obj 0))
  let s : SSet.coherentIso.{u} ⟶ SSet.coherentIso.{u} :=
    (SSet.coherentIso.homEquivVertices _).symm swapLabel
  have hs_label : ∀ v : SSet.coherentIso.{u} _⦋0⦌, ((s.app (op ⦋0⦌)) v).obj 0 = swapLabel v :=
    fun v ↦ congrFun ((SSet.coherentIso.homEquivVertices _).apply_symm_apply swapLabel) v
  have hs_inv : s ≫ s = 𝟙 SSet.coherentIso.{u} := by
    apply (SSet.coherentIso.homEquivVertices _).injective
    funext v
    rw [SSet.coherentIso.homEquivVertices_comp_apply]
    change (s.app (op ⦋0⦌) (s.app (op ⦋0⦌) v)).obj 0 = v.obj 0
    rw [hs_label]
    dsimp only [swapLabel]
    rw [hs_label]
    simp [swapLabel]
  exact { hom := s, inv := s, hom_inv_id := hs_inv, inv_hom_id := hs_inv }

/-- Both endpoint inclusions `Δ[0] ⟶ coherentIso` are right anodyne. -/
private theorem isRightAnodyne_coherentIso_const (b : Bool) :
    IsRightAnodyne (SSet.const (if b then SSet.coherentIso.x₁ else SSet.coherentIso.x₀) :
      (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) := by
  have hLeft0 : IsLeftAnodyne (SSet.const SSet.coherentIso.x₀ :
      (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) := by
    rw [← SSet.coherentIso.sourceInclusion_eq_const, isLeftAnodyne_iff_leftAnodyneExtensions]
    exact LeanFormalizations.Quasicategories.leftAnodyneExtensions_coherentSource
  have hRight0 : IsRightAnodyne (SSet.const SSet.coherentIso.x₀ :
      (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) := by
    rw [isRightAnodyne_iff_op_isLeftAnodyne]
    let e0 : (Δ[0] : SSet.{u}).op ≅ Δ[0] := SSet.stdSimplex.opIso ⦋0⦌
    have hsq : SSet.opFunctor.map (SSet.const SSet.coherentIso.x₀ :
        (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) ≫ coherentIsoOpIso.hom =
        e0.hom ≫ (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) := by
      apply (SSet.coherentIso.homEquivVertices _).injective
      funext v
      rw [SSet.coherentIso.homEquivVertices_comp_apply,
        SSet.coherentIso.homEquivVertices_comp_apply]
      change ((coherentIsoOpIso.hom.app (op ⦋0⦌))
        ((SSet.opFunctor.map (SSet.const SSet.coherentIso.x₀)).app (op ⦋0⦌) v)).obj 0 = _
      have hlbl : ∀ w : SSet.coherentIso.{u}.op _⦋0⦌,
          ((coherentIsoOpIso.hom.app (op ⦋0⦌)) w).obj 0 = (SSet.opObjEquiv w).obj 0 := fun w ↦
        congrFun ((SSet.coherentIso.homEquivVertices _).apply_symm_apply
          (fun z : SSet.coherentIso.{u}.op _⦋0⦌ ↦ (SSet.opObjEquiv z).obj 0)) w
      rw [hlbl]
      rfl
    intro X Y r hr
    exact (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoMk (f := Arrow.mk (SSet.opFunctor.map
        (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)))
        (g := Arrow.mk (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso))
        e0 coherentIsoOpIso hsq.symm) r).2 (hLeft0 r hr)
  cases b with
  | false => exact hRight0
  | true =>
    have hswap : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) ≫
        coherentIsoSwap.hom = SSet.const SSet.coherentIso.x₁ := by
      apply (SSet.coherentIso.homEquivVertices _).injective
      funext v
      rw [SSet.coherentIso.homEquivVertices_comp_apply]
      change ((coherentIsoSwap.hom.app (op ⦋0⦌)) SSet.coherentIso.x₀).obj 0 =
        SSet.coherentIso.x₁.obj 0
      have hlbl := congrFun ((SSet.coherentIso.homEquivVertices _).apply_symm_apply
        (fun w : SSet.coherentIso.{u} _⦋0⦌ ↦
          WalkingIso.equivBool.symm (!WalkingIso.equivBool (w.obj 0))))
        SSet.coherentIso.x₀
      exact hlbl.trans rfl
    intro X Y r hr
    exact (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoMk (f := Arrow.mk (SSet.const SSet.coherentIso.x₀ :
        (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso))
        (g := Arrow.mk (SSet.const SSet.coherentIso.x₁ :
        (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso))
        (Iso.refl _) coherentIsoSwap
        (by dsimp only [Arrow.mk_hom, Iso.refl_hom]; rw [Category.id_comp, hswap])) r).1
      (hRight0 r hr)

/-- Relative colimits are invariant under a coherent-isomorphism homotopy of cones over a fixed
base diagram `A ⟶ C`. -/
private theorem trivialKanFibrations_relativeComparison_iff_of_coherentIso
    {A C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : C ⟶ D) [InnerFibration p]
    (H : simplicialJoin A SSet.coherentIso.{u} ⟶ C) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison (simplicialJoinInl A Δ[0])
      (simplicialJoinBifunctor.map (𝟙 A ×ₘ (SSet.const SSet.coherentIso.x₀ :
        (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)) ≫ H) p) ↔
    trivialKanFibrations (simplicialUndercategoryRelativeComparison (simplicialJoinInl A Δ[0])
      (simplicialJoinBifunctor.map (𝟙 A ×ₘ (SSet.const SSet.coherentIso.x₁ :
        (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)) ≫ H) p) := by
  -- For either endpoint `b : Bool`, restricting `H` along `𝟙 A ⋆ const x_b` induces trivial Kan
  -- fibrations on both source and target of `simplicialUndercategoryRelativeComparison`.
  have hStep : ∀ b : Bool,
      trivialKanFibrations (simplicialUndercategoryRelativeComparison
        (simplicialJoinInl A SSet.coherentIso.{u}) H p) ↔
      trivialKanFibrations (simplicialUndercategoryRelativeComparison (simplicialJoinInl A Δ[0])
        (simplicialJoinBifunctor.map (𝟙 A ×ₘ (SSet.const
          (if b then SSet.coherentIso.x₁ else SSet.coherentIso.x₀) :
            (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)) ≫ H) p) := by
    intro b
    let k : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso :=
      SSet.const (if b then SSet.coherentIso.x₁ else SSet.coherentIso.x₀)
    let j : simplicialJoin A (Δ[0] : SSet.{u}) ⟶ simplicialJoin A SSet.coherentIso :=
      simplicialJoinBifunctor.map (𝟙 A ×ₘ k)
    have hj : IsRightAnodyne j := isRightAnodyne_simplicialJoin_map_id (isRightAnodyne_coherentIso_const b)
    have hj_inl : simplicialJoinInl A (Δ[0] : SSet.{u}) ≫ j =
        simplicialJoinInl A SSet.coherentIso := by
      simpa only [Category.id_comp] using simplicialJoinInl_naturality (𝟙 A) k
    let inlA := simplicialJoinInl A (Δ[0] : SSet.{u})
    let inlJ := simplicialJoinInl A SSet.coherentIso.{u}
    let : Mono inlA := mono_simplicialJoinInl A (Δ[0] : SSet.{u})
    let : Mono inlJ := mono_simplicialJoinInl A SSet.coherentIso.{u}
    let H' := j ≫ H
    have hH'_inl : inlA ≫ H' = inlJ ≫ H := by rw [← Category.assoc, hj_inl]
    let compH := simplicialUndercategoryRelativeComparison inlJ H p
    let compH' := simplicialUndercategoryRelativeComparison inlA H' p
    let topMap : simplicialUndercategory H ⟶ simplicialUndercategory H' :=
      simplicialUndercategoryChange (r := H') H j (𝟙 C) (by simp [H'])
    let leftIso : simplicialUndercategory (inlJ ≫ H) ≅ simplicialUndercategory (inlA ≫ H') :=
      eqToIso (congrArg simplicialUndercategory hH'_inl.symm)
    let baseIso : simplicialUndercategory (inlJ ≫ H ≫ p) ≅
        simplicialUndercategory (inlA ≫ H' ≫ p) :=
      eqToIso (congrArg simplicialUndercategory (by rw [← Category.assoc, ← Category.assoc, hH'_inl]))
    let rightMap : simplicialUndercategory (H ≫ p) ⟶ simplicialUndercategory (H' ≫ p) :=
      simplicialUndercategoryChange (r := H' ≫ p) (H ≫ p) j (𝟙 D) (by simp [H'])
    have hleft : simplicialUndercategoryChange (r := inlJ ≫ H ≫ p) (inlJ ≫ H) (𝟙 A) p (by simp) ≫
        baseIso.hom =
        leftIso.hom ≫ simplicialUndercategoryChange (r := inlA ≫ H' ≫ p) (inlA ≫ H') (𝟙 A) p
          (by simp) := by
      have hcast : ∀ {g₁ g₂ : A ⟶ C} (hg : g₁ = g₂)
          (hw₁ : 𝟙 A ≫ g₁ ≫ p = g₁ ≫ p) (hw₂ : 𝟙 A ≫ g₂ ≫ p = g₂ ≫ p),
          simplicialUndercategoryChange (r := g₁ ≫ p) g₁ (𝟙 A) p hw₁ ≫
            (eqToIso (congrArg (fun g ↦ simplicialUndercategory (g ≫ p)) hg)).hom =
          (eqToIso (congrArg simplicialUndercategory hg)).hom ≫
            simplicialUndercategoryChange (r := g₂ ≫ p) g₂ (𝟙 A) p hw₂ := by
        rintro _ _ rfl hw₁ hw₂; simp
      simpa only [leftIso, baseIso, Category.assoc] using hcast hH'_inl.symm (by simp) (by simp)
    have hright : simplicialUndercategoryChange (r := inlJ ≫ H ≫ p) (H ≫ p) inlJ (𝟙 D) (by simp) ≫
        baseIso.hom =
        rightMap ≫ simplicialUndercategoryChange (r := inlA ≫ H' ≫ p) (H' ≫ p) inlA (𝟙 D) (by simp) := by
      have hcast : ∀ {r : A ⟶ D} (hr : inlJ ≫ H ≫ p = r) (hw : inlJ ≫ (H ≫ p) ≫ 𝟙 D = r),
          simplicialUndercategoryChange (r := inlJ ≫ H ≫ p) (H ≫ p) inlJ (𝟙 D) (by simp) ≫
            (eqToIso (congrArg simplicialUndercategory hr)).hom =
          simplicialUndercategoryChange (r := r) (H ≫ p) inlJ (𝟙 D) hw := by
        rintro _ rfl hw; exact Category.comp_id _
      rw [hcast (by rw [← Category.assoc, ← Category.assoc, hH'_inl]) (by
        rw [Category.comp_id, ← Category.assoc, ← Category.assoc, hH'_inl])]
      exact ((undercategoryChange_comp' _ _ _ _ _ _ _).trans
        (undercategoryChange_congr' hj_inl (Category.comp_id _))).symm
    let botMap : relativeSimplicialUndercategory inlJ H p ⟶
        relativeSimplicialUndercategory inlA H' p :=
      pullback.map _ _ _ _ leftIso.hom rightMap baseIso.hom hleft hright
    have hsq : compH ≫ botMap = topMap ≫ compH' := by
      apply pullback.hom_ext
      · calc (compH ≫ botMap) ≫ pullback.fst _ _
            = compH ≫ (botMap ≫ pullback.fst _ _) := Category.assoc _ _ _
          _ = compH ≫ (pullback.fst _ _ ≫ leftIso.hom) :=
              congrArg (compH ≫ ·) (pullback.lift_fst _ _ _)
          _ = (compH ≫ pullback.fst _ _) ≫ leftIso.hom := (Category.assoc _ _ _).symm
          _ = simplicialUndercategoryChange (r := inlJ ≫ H) H inlJ (𝟙 C) (by simp) ≫ leftIso.hom :=
              congrArg (· ≫ leftIso.hom) (simplicialUndercategoryRelativeComparison_fst inlJ H p)
          _ = topMap ≫ simplicialUndercategoryChange (r := inlA ≫ H') H' inlA (𝟙 C) (by simp) := by
              have hcast : ∀ {r : A ⟶ C} (hr : inlJ ≫ H = r) (hw : inlJ ≫ H ≫ 𝟙 C = r),
                  simplicialUndercategoryChange (r := inlJ ≫ H) H inlJ (𝟙 C) (by simp) ≫
                    (eqToIso (congrArg simplicialUndercategory hr)).hom =
                  simplicialUndercategoryChange (r := r) H inlJ (𝟙 C) hw := by
                rintro _ rfl hw; exact Category.comp_id _
              rw [hcast hH'_inl.symm (by rw [Category.comp_id, hH'_inl])]
              exact ((undercategoryChange_comp' _ _ _ _ _ _ _).trans
                (undercategoryChange_congr' hj_inl (Category.comp_id _))).symm
          _ = topMap ≫ (compH' ≫ pullback.fst _ _) :=
              congrArg (topMap ≫ ·) (simplicialUndercategoryRelativeComparison_fst inlA H' p).symm
          _ = (topMap ≫ compH') ≫ pullback.fst _ _ := (Category.assoc _ _ _).symm
      · calc (compH ≫ botMap) ≫ pullback.snd _ _
            = compH ≫ (botMap ≫ pullback.snd _ _) := Category.assoc _ _ _
          _ = compH ≫ (pullback.snd _ _ ≫ rightMap) :=
              congrArg (compH ≫ ·) (pullback.lift_snd _ _ _)
          _ = (compH ≫ pullback.snd _ _) ≫ rightMap := (Category.assoc _ _ _).symm
          _ = simplicialUndercategoryChange (r := H ≫ p) H (𝟙 _) p (by simp) ≫ rightMap :=
              congrArg (· ≫ rightMap) (simplicialUndercategoryRelativeComparison_snd inlJ H p)
          _ = topMap ≫ simplicialUndercategoryChange (r := H' ≫ p) H' (𝟙 _) p (by simp) :=
              (undercategoryChange_comp' _ _ _ _ _ _ _).trans
                ((undercategoryChange_congr' ((Category.comp_id _).trans (Category.id_comp _).symm)
                  ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
                  (undercategoryChange_comp' _ _ _ _ _ _ _).symm)
          _ = topMap ≫ (compH' ≫ pullback.snd _ _) :=
              congrArg (topMap ≫ ·) (simplicialUndercategoryRelativeComparison_snd inlA H' p).symm
          _ = (topMap ≫ compH') ≫ pullback.snd _ _ := (Category.assoc _ _ _).symm
    have htop_triv : trivialKanFibrations topMap :=
      trivialKanFibrations_simplicialUndercategoryRestrict j hj H
    have htop_eq : SSet.categoricalEquivalences topMap := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms,
        ← SSet.categoricalFibrations_inf_categoricalEquivalences] at htop_triv
      exact htop_triv.2
    have hright_triv : trivialKanFibrations rightMap := by
      have h1 := trivialKanFibrations_simplicialUndercategoryRestrict j hj (H ≫ p)
      have heq : j ≫ H ≫ p = H' ≫ p := (Category.assoc j H p).symm
      have hIso : ∀ {r : simplicialJoin A (Δ[0] : SSet.{u}) ⟶ D} (hr : j ≫ H ≫ p = r)
          (hw : j ≫ (H ≫ p) ≫ 𝟙 D = r),
          simplicialUndercategoryChange (r := j ≫ H ≫ p) (H ≫ p) j (𝟙 D) (by simp) ≫
            (eqToIso (congrArg simplicialUndercategory hr)).hom =
          simplicialUndercategoryChange (r := r) (H ≫ p) j (𝟙 D) hw := by
        rintro _ rfl hw; exact Category.comp_id _
      have hcomp : rightMap = simplicialUndercategoryChange (r := j ≫ H ≫ p) (H ≫ p) j (𝟙 D)
          (by simp) ≫ (eqToIso (congrArg simplicialUndercategory heq)).hom :=
        (hIso heq _).symm
      rw [hcomp, trivialKanFibrations_eq_rlp_monomorphisms]
      rw [trivialKanFibrations_eq_rlp_monomorphisms] at h1
      exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ h1 (MorphismProperty.of_isIso _ _)
    have hright_eq : SSet.categoricalEquivalences rightMap := by
      rw [trivialKanFibrations_eq_rlp_monomorphisms,
        ← SSet.categoricalFibrations_inf_categoricalEquivalences] at hright_triv
      exact hright_triv.2
    have hRightIso₁ : SSet.quasicategoryIsofibrations
        (simplicialUndercategoryChange (r := inlJ ≫ H ≫ p) (H ≫ p) inlJ (𝟙 D) (by simp)) :=
      quasicategoryIsofibrations_of_isLeftFibration
        (isLeftFibration_simplicialUndercategoryRestrict inlJ (H ≫ p))
    have hRightIso₂ : SSet.quasicategoryIsofibrations
        (simplicialUndercategoryChange (r := inlA ≫ H' ≫ p) (H' ≫ p) inlA (𝟙 D) (by simp)) :=
      quasicategoryIsofibrations_of_isLeftFibration
        (isLeftFibration_simplicialUndercategoryRestrict inlA (H' ≫ p))
    have : (simplicialUndercategory (inlJ ≫ H)).Quasicategory :=
      quasicategory_simplicialUndercategory (inlJ ≫ H)
    have : (simplicialUndercategory (inlJ ≫ H ≫ p)).Quasicategory :=
      quasicategory_simplicialUndercategory (inlJ ≫ H ≫ p)
    have : (simplicialUndercategory (inlA ≫ H')).Quasicategory :=
      quasicategory_simplicialUndercategory (inlA ≫ H')
    have : (simplicialUndercategory (inlA ≫ H' ≫ p)).Quasicategory :=
      quasicategory_simplicialUndercategory (inlA ≫ H' ≫ p)
    have hbot_eq : SSet.categoricalEquivalences botMap :=
      categoricalEquivalences_of_pullbackMap
        (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
        hRightIso₁ hRightIso₂ hleft hright
        (MorphismProperty.of_isIso _ _) (MorphismProperty.of_isIso _ _) hright_eq
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    have hInner₁ : InnerFibration
        (simplicialUndercategoryChange (r := inlJ ≫ H ≫ p) (H ≫ p) inlJ (𝟙 D) (by simp)) :=
      ((SSet.quasicategoryIsofibrations_iff _).1 hRightIso₁).1
    have hInner₂ : InnerFibration
        (simplicialUndercategoryChange (r := inlA ≫ H' ≫ p) (H' ≫ p) inlA (𝟙 D) (by simp)) :=
      ((SSet.quasicategoryIsofibrations_iff _).1 hRightIso₂).1
    have : InnerFibration (pullback.fst
        (simplicialUndercategoryChange (r := inlJ ≫ H ≫ p) (inlJ ≫ H) (𝟙 A) p (by simp))
        (simplicialUndercategoryChange (r := inlJ ≫ H ≫ p) (H ≫ p) inlJ (𝟙 D) (by simp))) :=
      innerFibration_of_isPullback' (IsPullback.of_hasPullback _ _).flip hInner₁
    have : InnerFibration (pullback.fst
        (simplicialUndercategoryChange (r := inlA ≫ H' ≫ p) (inlA ≫ H') (𝟙 A) p (by simp))
        (simplicialUndercategoryChange (r := inlA ≫ H' ≫ p) (H' ≫ p) inlA (𝟙 D) (by simp))) :=
      innerFibration_of_isPullback' (IsPullback.of_hasPullback _ _).flip hInner₂
    have : (relativeSimplicialUndercategory inlJ H p).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.fst _ _)
    have : (relativeSimplicialUndercategory inlA H' p).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.fst _ _)
    exact trivialKanFibrations_iff_of_square_categoricalEquivalences hsq
      (isLeftFibration_simplicialUndercategoryRelativeComparison inlJ H p)
      (isLeftFibration_simplicialUndercategoryRelativeComparison inlA H' p)
      htop_eq hbot_eq
  exact (hStep false).symm.trans (hStep true)

/-- **HTT Proposition 4.3.1.8**. Let `p : C ⟶ D` be a coCartesian fibration of ∞-categories,
`i : A ⟶ B` a cofinal map, `q : B ⟶ C` a diagram, and `q' : B ⋆ Δ[0] ⟶ D` a cone extending
`q ≫ p`. If `i ≫ q` admits a `p`-colimit diagram lifting `(i ⋆ 𝟙 Δ[0]) ≫ q'`, then `q` admits
a `p`-colimit diagram lifting `q'`. -/
theorem exists_relativeColimit_of_isCofinal_of_isCocartesianFibration
    {A B C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (p : C ⟶ D) (hp : IsCocartesianFibration p) {i : A ⟶ B} (hi : IsCofinal i)
    (q : B ⟶ C) (q' : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ D)
    (hq' : simplicialJoinInl B (Δ[0] : SSet.{u}) ≫ q' = q ≫ p)
    (hExists : ∃ r : simplicialJoin A (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl A (Δ[0] : SSet.{u}) ≫ r = i ≫ q ∧
      r ≫ p = simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q' ∧
      trivialKanFibrations
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl A Δ[0]) r p)) :
    ∃ qBar : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl B (Δ[0] : SSet.{u}) ≫ qBar = q ∧
      qBar ≫ p = q' ∧
      trivialKanFibrations
        (simplicialUndercategoryRelativeComparison (simplicialJoinInl B Δ[0]) qBar p) := by
  let : InnerFibration p := ((SSet.quasicategoryIsofibrations_iff p).1 hp.quasicategoryIsofibrations).1
  obtain ⟨r, hr_inl, hr_p, hr_colim⟩ := hExists
  -- Step 1: Set up `C_{q/} ⟶ P := C_{(i ≫ q)/} ×_{D_{(i ≫ q ≫ p)/}} D_{(q ≫ p)/} ⟶ D_{(q ≫ p)/}`.
  let pB := simplicialUndercategoryPostcomp q p
  let pA := simplicialUndercategoryPostcomp (i ≫ q) p
  let restC : simplicialUndercategory q ⟶ simplicialUndercategory (i ≫ q) :=
    simplicialUndercategoryChange (r := i ≫ q) q i (𝟙 C) (by simp)
  let restD : simplicialUndercategory (q ≫ p) ⟶ simplicialUndercategory ((i ≫ q) ≫ p) :=
    simplicialUndercategoryChange (r := (i ≫ q) ≫ p) (q ≫ p) i (𝟙 D) (by simp)
  have hsq_CD : restC ≫ pA = pB ≫ restD :=
    (undercategoryChange_comp' _ _ _ _ _ _ _).trans
      ((undercategoryChange_congr' ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
        (undercategoryChange_comp' _ _ _ _ _ _ _).symm)
  let P := pullback pA restD
  let f : simplicialUndercategory q ⟶ P := pullback.lift restC pB hsq_CD
  have : (simplicialUndercategory q).Quasicategory := quasicategory_simplicialUndercategory q
  have : (simplicialUndercategory (i ≫ q)).Quasicategory :=
    quasicategory_simplicialUndercategory (i ≫ q)
  have : (simplicialUndercategory (q ≫ p)).Quasicategory :=
    quasicategory_simplicialUndercategory (q ≫ p)
  have : (simplicialUndercategory ((i ≫ q) ≫ p)).Quasicategory :=
    quasicategory_simplicialUndercategory ((i ≫ q) ≫ p)
  -- `pB` and `pA` are coCartesian fibrations, hence isofibrations.
  have hpB_cocart : IsCocartesianFibration pB :=
    hp.isCocartesianFibration_simplicialUndercategoryPostcomp q
  have hpA_cocart : IsCocartesianFibration pA :=
    hp.isCocartesianFibration_simplicialUndercategoryPostcomp (i ≫ q)
  have hpB_iso : SSet.quasicategoryIsofibrations pB := hpB_cocart.quasicategoryIsofibrations
  have hpA_iso : SSet.quasicategoryIsofibrations pA := hpA_cocart.quasicategoryIsofibrations
  have hPsnd_cocart : IsCocartesianFibration (pullback.snd pA restD) :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback pA restD) hpA_cocart
  have hPsnd_iso : SSet.quasicategoryIsofibrations (pullback.snd pA restD) :=
    hPsnd_cocart.quasicategoryIsofibrations
  -- Step 2: `restC` and `restD` are categorical equivalences, so `pullback.fst pA restD` and `f`
  -- are categorical equivalences.
  have hrestC_eq : SSet.categoricalEquivalences restC :=
    hi.categoricalEquivalences_simplicialUndercategoryRestrict q
  have hrestD_eq : SSet.categoricalEquivalences restD := by
    have h1 := hi.categoricalEquivalences_simplicialUndercategoryRestrict (q ≫ p)
    have heq : i ≫ q ≫ p = (i ≫ q) ≫ p := (Category.assoc i q p).symm
    have hIso : ∀ {g : A ⟶ D} (hg : i ≫ q ≫ p = g) (hw : i ≫ (q ≫ p) ≫ 𝟙 D = g),
        simplicialUndercategoryChange (r := i ≫ q ≫ p) (q ≫ p) i (𝟙 D) (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hg)).hom =
          simplicialUndercategoryChange (r := g) (q ≫ p) i (𝟙 D) hw := by
      rintro _ rfl hw; exact Category.comp_id _
    have hcomp : restD = simplicialUndercategoryChange (r := i ≫ q ≫ p) (q ≫ p) i (𝟙 D) (by simp) ≫
        (eqToIso (congrArg simplicialUndercategory heq)).hom :=
      (hIso heq _).symm
    rw [hcomp]
    exact SSet.categoricalEquivalences.comp_mem _ _ h1 (MorphismProperty.of_isIso _ _)
  have hPfst_eq : SSet.categoricalEquivalences (pullback.fst pA restD) := by
    -- Compare the pullback `P = pullback pA restD` with `C_{(i ≫ q)/} = pullback pA (𝟙 _)`.
    have hpbId : IsPullback (𝟙 (simplicialUndercategory (i ≫ q))) pA pA (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    exact categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback pA restD).flip hpbId.flip
      hpA_iso hpA_iso (by simp) (by simp)
      hrestD_eq (SSet.categoricalEquivalences.id_mem _) (SSet.categoricalEquivalences.id_mem _)
      pullback.condition rfl
  have hf_eq : SSet.categoricalEquivalences f :=
    SSet.categoricalEquivalences.of_postcomp f (pullback.fst pA restD) hPfst_eq
      (by rw [pullback.lift_fst]; exact hrestC_eq)
  -- Step 3: Pull `f : C_{q/} ⟶ P` back along the vertex `vB : Δ[0] ⟶ D_{(q ≫ p)/}` representing `q'`.
  let vB : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (q ≫ p) :=
    (simplicialUndercategoryHomEquiv (q ≫ p) Δ[0]).symm ⟨q', hq'⟩
  let vA : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory ((i ≫ q) ≫ p) :=
    vB ≫ restD
  have hvA_val : (simplicialUndercategoryHomEquiv ((i ≫ q) ≫ p) Δ[0] vA).val =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q' := by
    dsimp only [vA]
    rw [simplicialUndercategoryHomEquiv_change, Category.comp_id]
    dsimp only [vB]
    rw [Equiv.apply_symm_apply]
  let FibB := pullback pB vB
  let FibA := pullback pA vA
  have hpbP : IsPullback (pullback.lift (pullback.fst pA vA) (pullback.snd pA vA ≫ vB)
      ((pullback.condition (f := pA) (g := vA)).trans (Category.assoc _ _ _).symm))
      (pullback.snd pA vA) (pullback.snd pA restD) vB := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk _ _ (pullback.lift_snd _ _ _)) fun s ↦ ?_)
    have hs_w : s.fst ≫ pullback.snd pA restD = s.snd ≫ vB := s.condition
    have hsA : (s.fst ≫ pullback.fst pA restD) ≫ pA = s.snd ≫ vA :=
      calc (s.fst ≫ pullback.fst pA restD) ≫ pA
          = s.fst ≫ (pullback.fst pA restD ≫ pA) := Category.assoc _ _ _
        _ = s.fst ≫ (pullback.snd pA restD ≫ restD) := congrArg (s.fst ≫ ·) pullback.condition
        _ = (s.fst ≫ pullback.snd pA restD) ≫ restD := (Category.assoc _ _ _).symm
        _ = (s.snd ≫ vB) ≫ restD := congrArg (· ≫ restD) hs_w
        _ = s.snd ≫ vA := Category.assoc _ _ _
    refine ⟨pullback.lift (s.fst ≫ pullback.fst pA restD) s.snd hsA, ?_, ?_, ?_⟩
    · apply pullback.hom_ext
      · exact (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))
      · calc (pullback.lift (s.fst ≫ pullback.fst pA restD) s.snd hsA ≫
              pullback.lift (pullback.fst pA vA) (pullback.snd pA vA ≫ vB) _) ≫
              pullback.snd pA restD
            = pullback.lift (s.fst ≫ pullback.fst pA restD) s.snd hsA ≫
              (pullback.lift (pullback.fst pA vA) (pullback.snd pA vA ≫ vB) _ ≫
                pullback.snd pA restD) := Category.assoc _ _ _
          _ = pullback.lift (s.fst ≫ pullback.fst pA restD) s.snd hsA ≫
              (pullback.snd pA vA ≫ vB) := congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)
          _ = (pullback.lift (s.fst ≫ pullback.fst pA restD) s.snd hsA ≫
              pullback.snd pA vA) ≫ vB := (Category.assoc _ _ _).symm
          _ = s.snd ≫ vB := congrArg (· ≫ vB) (pullback.lift_snd _ _ _)
          _ = s.fst ≫ pullback.snd pA restD := hs_w.symm
    · exact pullback.lift_snd _ _ _
    · intro m hm₁ hm₂
      dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd] at m hm₁ hm₂
      exact pullback.hom_ext
        (calc m ≫ pullback.fst pA vA
            = m ≫ (pullback.lift (pullback.fst pA vA) (pullback.snd pA vA ≫ vB) _ ≫
                pullback.fst pA restD) := congrArg (m ≫ ·) (pullback.lift_fst _ _ _).symm
          _ = (m ≫ pullback.lift (pullback.fst pA vA) (pullback.snd pA vA ≫ vB) _) ≫
                pullback.fst pA restD := (Category.assoc _ _ _).symm
          _ = s.fst ≫ pullback.fst pA restD := congrArg (· ≫ pullback.fst pA restD) hm₁
          _ = pullback.lift (s.fst ≫ pullback.fst pA restD) s.snd hsA ≫ pullback.fst pA vA :=
              (pullback.lift_fst _ _ _).symm)
        (hm₂.trans (pullback.lift_snd _ _ _).symm)
  let φ : FibB ⟶ FibA :=
    pullback.lift (pullback.fst pB vB ≫ restC) (pullback.snd pB vB)
      (calc (pullback.fst pB vB ≫ restC) ≫ pA
          = pullback.fst pB vB ≫ (restC ≫ pA) := Category.assoc _ _ _
        _ = pullback.fst pB vB ≫ (pB ≫ restD) := congrArg (pullback.fst pB vB ≫ ·) hsq_CD
        _ = (pullback.fst pB vB ≫ pB) ≫ restD := (Category.assoc _ _ _).symm
        _ = (pullback.snd pB vB ≫ vB) ≫ restD := congrArg (· ≫ restD) pullback.condition
        _ = pullback.snd pB vB ≫ vA := Category.assoc _ _ _)
  have hφ_fst : φ ≫ pullback.fst pA vA = pullback.fst pB vB ≫ restC := pullback.lift_fst _ _ _
  have hφ_snd : φ ≫ pullback.snd pA vA = pullback.snd pB vB := pullback.lift_snd _ _ _
  have hφ_eq : SSet.categoricalEquivalences φ := by
    have : (Δ[0] : SSet.{u}).Quasicategory := inferInstance
    refine categoricalEquivalences_of_pullbackMap
      (IsPullback.of_hasPullback pB vB).flip hpbP.flip
      hpB_iso hPsnd_iso (by simp) (by rw [Category.comp_id, pullback.lift_snd])
      (SSet.categoricalEquivalences.id_mem _) (SSet.categoricalEquivalences.id_mem _) hf_eq
      (by rw [Category.comp_id, hφ_snd]) ?_
    apply pullback.hom_ext
    · calc (φ ≫ pullback.lift (pullback.fst pA vA) (pullback.snd pA vA ≫ vB) _) ≫
            pullback.fst pA restD
          = φ ≫ (pullback.lift (pullback.fst pA vA) (pullback.snd pA vA ≫ vB) _ ≫
              pullback.fst pA restD) := Category.assoc _ _ _
        _ = φ ≫ pullback.fst pA vA := congrArg (φ ≫ ·) (pullback.lift_fst _ _ _)
        _ = pullback.fst pB vB ≫ restC := hφ_fst
        _ = pullback.fst pB vB ≫ (f ≫ pullback.fst pA restD) :=
            congrArg (pullback.fst pB vB ≫ ·) (pullback.lift_fst _ _ _).symm
        _ = (pullback.fst pB vB ≫ f) ≫ pullback.fst pA restD := (Category.assoc _ _ _).symm
    · calc (φ ≫ pullback.lift (pullback.fst pA vA) (pullback.snd pA vA ≫ vB) _) ≫
            pullback.snd pA restD
          = φ ≫ (pullback.lift (pullback.fst pA vA) (pullback.snd pA vA ≫ vB) _ ≫
              pullback.snd pA restD) := Category.assoc _ _ _
        _ = φ ≫ (pullback.snd pA vA ≫ vB) := congrArg (φ ≫ ·) (pullback.lift_snd _ _ _)
        _ = (φ ≫ pullback.snd pA vA) ≫ vB := (Category.assoc _ _ _).symm
        _ = pullback.snd pB vB ≫ vB := congrArg (· ≫ vB) hφ_snd
        _ = pullback.fst pB vB ≫ pB := pullback.condition.symm
        _ = pullback.fst pB vB ≫ (f ≫ pullback.snd pA restD) :=
            congrArg (pullback.fst pB vB ≫ ·) (pullback.lift_snd _ _ _).symm
        _ = (pullback.fst pB vB ≫ f) ≫ pullback.snd pA restD := (Category.assoc _ _ _).symm
  -- Step 4: Both fibers are quasicategories, so `φ` is essentially surjective on homotopy categories.
  have : InnerFibration (pullback.snd pB vB) :=
    innerFibration_of_isPullback' (IsPullback.of_hasPullback pB vB)
      ((SSet.quasicategoryIsofibrations_iff _).1 hpB_iso).1
  have : InnerFibration (pullback.snd pA vA) :=
    innerFibration_of_isPullback' (IsPullback.of_hasPullback pA vA)
      ((SSet.quasicategoryIsofibrations_iff _).1 hpA_iso).1
  have : FibB.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd pB vB)
  have : FibA.Quasicategory := SSet.quasicategory_of_innerFibration (pullback.snd pA vA)
  let : (mapHomotopyCategory φ).IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences hφ_eq
  -- Represent `r` as a vertex `rFib` of `FibA`.
  let rU : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (i ≫ q) :=
    (simplicialUndercategoryHomEquiv (i ≫ q) Δ[0]).symm ⟨r, hr_inl⟩
  have hrU_pA : rU ≫ pA = vA := by
    apply (simplicialUndercategoryHomEquiv ((i ≫ q) ≫ p) Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp, hvA_val]
    dsimp only [rU]
    rw [Equiv.apply_symm_apply]
    exact hr_p
  let rFibPt : (Δ[0] : SSet.{u}) ⟶ FibA :=
    pullback.lift rU (𝟙 Δ[0]) (by rw [Category.id_comp, hrU_pA])
  let rFib : FibA _⦋0⦌ := SSet.yonedaEquiv rFibPt
  obtain ⟨z, ⟨eIso⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory φ)
    (SSet.HomotopyCategory.mk rFib)
  obtain ⟨x, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective z
  obtain ⟨J, hJ₀, hJ₁⟩ := LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices
    (x := rFib) (y := φ.app (op ⦋0⦌) x) eIso.symm
  -- Extract the lifted cone `qBar : B ⋆ Δ[0] ⟶ C` from `x : FibB _⦋0⦌`.
  let xPt : (Δ[0] : SSet.{u}) ⟶ FibB := SSet.const x
  let qBar : simplicialJoin B (Δ[0] : SSet.{u}) ⟶ C :=
    (simplicialUndercategoryHomEquiv q Δ[0] (xPt ≫ pullback.fst pB vB)).val
  have hqBar_inl : simplicialJoinInl B (Δ[0] : SSet.{u}) ≫ qBar = q :=
    (simplicialUndercategoryHomEquiv q Δ[0] (xPt ≫ pullback.fst pB vB)).property
  have hqBar_p : qBar ≫ p = q' := by
    have h1 := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (q ≫ p) Δ[0] z).val)
      (by
        calc (xPt ≫ pullback.fst pB vB) ≫ pB
            = xPt ≫ (pullback.fst pB vB ≫ pB) := Category.assoc _ _ _
          _ = xPt ≫ (pullback.snd pB vB ≫ vB) := by rw [pullback.condition]
          _ = (xPt ≫ pullback.snd pB vB) ≫ vB := (Category.assoc _ _ _).symm
          _ = 𝟙 Δ[0] ≫ vB := by rw [stdSimplex.isTerminalObj₀.hom_ext (xPt ≫ pullback.snd pB vB) (𝟙 _)]
          _ = vB := Category.id_comp vB)
    rw [simplicialUndercategoryHomEquiv_postcomp] at h1
    dsimp only [vB] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  -- Step 5: Connect `r` and `(i ⋆ 𝟙 Δ[0]) ≫ qBar` via `H : A ⋆ coherentIso ⟶ C` from `J`.
  let H : simplicialJoin A SSet.coherentIso.{u} ⟶ C :=
    (simplicialUndercategoryHomEquiv (i ≫ q) SSet.coherentIso (J ≫ pullback.fst pA vA)).val
  have hH₀ : simplicialJoinBifunctor.map (𝟙 A ×ₘ (SSet.const SSet.coherentIso.x₀ :
      (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)) ≫ H = r := by
    rw [← simplicialUndercategoryHomEquiv_naturality]
    have hJ0_eq : (SSet.const SSet.coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) ≫ J =
        rFibPt := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      exact hJ₀
    rw [← Category.assoc, hJ0_eq]
    dsimp only [rFibPt]
    rw [pullback.lift_fst]
    dsimp only [rU]
    rw [Equiv.apply_symm_apply]
  have hH₁ : simplicialJoinBifunctor.map (𝟙 A ×ₘ (SSet.const SSet.coherentIso.x₁ :
      (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso)) ≫ H =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar := by
    rw [← simplicialUndercategoryHomEquiv_naturality]
    have hJ1_eq : (SSet.const SSet.coherentIso.x₁ : (Δ[0] : SSet.{u}) ⟶ SSet.coherentIso) ≫ J =
        xPt ≫ φ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, hJ₁, SSet.yonedaEquiv_comp]
      dsimp only [xPt]
      rw [SSet.yonedaEquiv_const]
    rw [← Category.assoc, hJ1_eq, Category.assoc, hφ_fst, ← Category.assoc,
      simplicialUndercategoryHomEquiv_change, Category.comp_id]
  have hqBar_i_colim : trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl A Δ[0])
        (simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ qBar) p) := by
    rw [← hH₁]
    exact (trivialKanFibrations_relativeComparison_iff_of_coherentIso p H).1 (hH₀.symm ▸ hr_colim)
  -- Step 6: Conclude by HTT Proposition 4.3.1.7!
  have hqBar_colim : trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (simplicialJoinInl B Δ[0]) qBar p) :=
    (trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal p hi qBar).2
      hqBar_i_colim
  exact ⟨qBar, hqBar_inl, hqBar_p, hqBar_colim⟩

end

end HigherToposTheory
