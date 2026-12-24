module

public import HigherToposTheory.Chapter6.GeometricMorphismCategories
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.LocalicTopoi
public import HigherToposTheory.Chapter5.AdjointFunctorCategories
public import HigherToposTheory.Chapter5.AdjunctionEquivalences
public import HigherToposTheory.Chapter5.RightAdjointUniqueness
public import HigherToposTheory.Chapter5.RightExactInvariance
public import HigherToposTheory.Chapter3.OppositeFunctorSimplicialSets
public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.LocalizationLeftAdjoints
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.FibrationDuality
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
import all HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs

/-!
# Geometric and algebraic morphism categories for arbitrary quasicategories

The ledger entries for
[HTT Definition 6.3.1.10 and Remark 6.3.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=620)
(April 9, 2017, printed p. 602, PDF p. 620) are the ∞-topos statements in
`HigherToposTheory.Chapter6.GeometricMorphismCategories` (`funGeometricMorphisms`,
`funInverseImages` and their antiequivalences). This module keeps the same constructions
for arbitrary quasicategories, together with the literal internal composition functors, as
groundwork for [HTT Proposition 6.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=632).

- `geometricMorphisms X Y` (`ClosedComplementSubtopos.geometricMorphisms`, re-exported by
  `LocalicTopoi` with `IsGeometricPushforward`) is the full subcategory of `Fun(X, Y)`
  spanned by maps admitting a left exact left adjoint, and `algebraicMorphisms Y X` is the
  full subcategory of `Fun(Y, X)` spanned by left exact maps admitting a right adjoint.
  For ∞-topoi these are the shared `funGeometricMorphisms`
  (`funGeometricMorphisms_eq_geometricMorphisms`) and `funInverseImages`
  (`funInverseImages_eq_algebraicMorphisms`).
- `exists_algebraicToGeometricEquivalence_of_section` restricts a section of the
  antiequivalence of HTT Proposition 5.2.6.2 (`AdjointFunctorCategories`) to a categorical
  equivalence `algebraicMorphisms Y X ⟶ (geometricMorphisms X Y)ᵒᵖ` pairing each left
  adjoint with a right adjoint, for arbitrary quasicategories.
- `exists_algebraicToGeometricEquivalence` supplies such an equivalence unconditionally.
- `geometricPostcomposition` and `algebraicPrecomposition` are the literal simplicial
  comparison maps of HTT Proposition 6.3.4.9.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.AdjointFunctorCategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Homotopy invariance of left exactness and left adjoints -/

/-- Left exactness is invariant under homotopy of functors. -/
theorem IsLeftExact.of_homotopic {A B : SSet.{u}} {f g : A ⟶ B}
    (hf : IsLeftExact f) (h : AreHomotopic f g) : IsLeftExact g := by
  let : B.Quasicategory := hf.2.1
  unfold IsLeftExact at hf ⊢
  rw [isKappaLeftExact_iff_op] at hf ⊢
  exact hf.of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h.op)

/-- Uniqueness of left adjoints up to homotopy (dual of HTT Remark 5.2.2.2), for
quasicategories in an arbitrary universe. This strengthens
`IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint`, which is stated only for
quasicategories in a successor universe `SSet.{u + 1}`. -/
theorem IsQuasicategoryLeftAdjoint.areHomotopic_leftAdjoint_of_universe {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {f f' : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint f g) (h' : IsQuasicategoryLeftAdjoint f' g) :
    AreHomotopic f f' := by
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  have hop : AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map f') :=
    h.op.areHomotopic_rightAdjoint h'.op
  have hop2 := hop.op
  let eC := SSet.opFunctorCompOpFunctorIso.app C
  let eD := SSet.opFunctorCompOpFunctorIso.app D
  have hf : f = eC.inv ≫ SSet.opFunctor.map (SSet.opFunctor.map f) ≫ eD.hom := by
    have hn := SSet.opFunctorCompOpFunctorIso.hom.naturality f
    change SSet.opFunctor.map (SSet.opFunctor.map f) ≫ eD.hom = eC.hom ≫ f at hn
    rw [hn, Iso.inv_hom_id_assoc]
  have hf' : f' = eC.inv ≫ SSet.opFunctor.map (SSet.opFunctor.map f') ≫ eD.hom := by
    have hn := SSet.opFunctorCompOpFunctorIso.hom.naturality f'
    change SSet.opFunctor.map (SSet.opFunctor.map f') ≫ eD.hom = eC.hom ≫ f' at hn
    rw [hn, Iso.inv_hom_id_assoc]
  rw [hf, hf']
  exact (hop2.comp_right eD.hom).comp_left eC.inv

/-! ### HTT Definition 6.3.1.10: `Fun_*(X, Y)` and `Fun^*(Y, X)` -/

/-- Predicate for the inverse-image (algebraic) map of a geometric morphism
(HTT Definition 6.3.1.10): a left exact functor `f : Y ⟶ X` admitting a right adjoint. -/
@[expose] def IsAlgebraicMorphismMap {Y X : SSet.{u}} (f : Y ⟶ X) : Prop :=
  (∃ g : X ⟶ Y, IsQuasicategoryLeftAdjoint f g) ∧ IsLeftExact f

theorem IsGeometricPushforward.of_geometricMorphism {X Y : SSet.{max (u + 1) v}}
    (f : GeometricMorphism.{u, v} X Y) : IsGeometricPushforward f.pushforward :=
  ⟨f.inverseImage, f.adjunction, f.leftExact⟩

theorem IsAlgebraicMorphismMap.of_geometricMorphism {X Y : SSet.{max (u + 1) v}}
    (f : GeometricMorphism.{u, v} X Y) : IsAlgebraicMorphismMap f.inverseImage :=
  ⟨⟨f.pushforward, f.adjunction⟩, f.leftExact⟩

theorem IsAlgebraicMorphismMap.comp {X Y Z : SSet.{u}} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z}
    (h₁ : IsAlgebraicMorphismMap f₁) (h₂ : IsAlgebraicMorphismMap f₂) :
    IsAlgebraicMorphismMap (f₁ ≫ f₂) := by
  obtain ⟨⟨g₁, hadj₁⟩, hlex₁⟩ := h₁
  obtain ⟨⟨g₂, hadj₂⟩, hlex₂⟩ := h₂
  exact ⟨⟨g₂ ≫ g₁, isQuasicategoryLeftAdjoint_comp _ _ _ _ hadj₁ hadj₂⟩, hlex₁.comp hlex₂⟩

theorem IsGeometricPushforward.of_areHomotopic {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {g g' : X ⟶ Y} (hg : IsGeometricPushforward g) (h : AreHomotopic g g') :
    IsGeometricPushforward g' := by
  obtain ⟨f, hadj, hlex⟩ := hg
  exact ⟨f, hadj.of_areHomotopic_right h, hlex⟩

theorem IsAlgebraicMorphismMap.of_areHomotopic {Y X : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {f f' : Y ⟶ X} (hf : IsAlgebraicMorphismMap f) (h : AreHomotopic f f') :
    IsAlgebraicMorphismMap f' := by
  obtain ⟨⟨g, hadj⟩, hlex⟩ := hf
  exact ⟨⟨g, hadj.of_areHomotopic_left h⟩, hlex.of_homotopic h⟩

/-- The full subcategory of `Fun(Y, X)` spanned by left exact maps `f^* : Y ⟶ X` admitting a
right adjoint (the arbitrary-quasicategory form of `Fun^*(Y, X)` in HTT Definition 6.3.1.10;
see `funInverseImages_eq_algebraicMorphisms` for ∞-topoi). -/
abbrev algebraicMorphisms (Y X : SSet.{u}) : (functorSimplicialSet Y X).Subcomplex :=
  fullSubcategory (functorSimplicialSet Y X) fun x ↦
    IsAlgebraicMorphismMap (functorSimplicialSetVertexEquiv Y X (HomotopyCategory.objEquiv x))

theorem geometricMorphisms_quasicategory (X Y : SSet.{u}) [Y.Quasicategory] :
    (geometricMorphisms X Y : SSet.{u}).Quasicategory := by
  let := functorSimplicialSet_quasicategory X Y
  exact fullSubcategory_quasicategory _

theorem algebraicMorphisms_quasicategory (Y X : SSet.{u}) [X.Quasicategory] :
    (algebraicMorphisms Y X : SSet.{u}).Quasicategory := by
  let := functorSimplicialSet_quasicategory Y X
  exact fullSubcategory_quasicategory _

/-- For ∞-topoi `X` and `Y`, `algebraicMorphisms Y X` is the shared `Fun^*(Y, X)` of HTT
Definition 6.3.1.10, `funInverseImages Y X`, as subcomplexes of `Fun(Y, X)`. -/
theorem funInverseImages_eq_algebraicMorphisms {X Y : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) (hY : IsInfinityTopos.{u, v} Y) :
    funInverseImages.{u, v} Y X = algebraicMorphisms Y X := by
  ext d x
  refine forall_congr' fun w ↦ ⟨?_, fun ⟨⟨f, hadj⟩, hlex⟩ ↦ ⟨⟨hX, hY, f, _, hadj, hlex⟩, rfl⟩⟩
  rintro ⟨φ, hφ⟩
  have hadj := φ.adjunction
  have hlex := φ.leftExact
  rw [hφ] at hadj hlex
  exact ⟨⟨φ.pushforward, hadj⟩, hlex⟩

/-- The Book vertex equivalence of `functorSimplicialSet X Y` agrees with the inverse of the
shared vertex equivalence of `(ihom X).obj Y` used to define `geometricMorphisms`. -/
theorem functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm (X Y : SSet.{u})
    (x : (functorSimplicialSet X Y) _⦋0⦌) :
    functorSimplicialSetVertexEquiv X Y x = (SSet.functionSpaceVertexEquiv X Y).symm x := by
  refine ((SSet.functionSpaceVertexEquiv X Y).symm_apply_eq.2 ?_).symm
  rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv, Equiv.symm_apply_apply]

theorem mem_geometricMorphisms_vertex {X Y : SSet.{u}} (x : (functorSimplicialSet X Y) _⦋0⦌) :
    x ∈ (geometricMorphisms X Y).obj (op ⦋0⦌) ↔
      IsGeometricPushforward (functorSimplicialSetVertexEquiv X Y x) := by
  rw [functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm]
  exact mem_fullSubcategory_obj_zero _ _

theorem mem_algebraicMorphisms_vertex {Y X : SSet.{u}} (x : (functorSimplicialSet Y X) _⦋0⦌) :
    x ∈ (algebraicMorphisms Y X).obj (op ⦋0⦌) ↔
      IsAlgebraicMorphismMap (functorSimplicialSetVertexEquiv Y X x) :=
  mem_fullSubcategory_obj_zero _ _

theorem geometricMorphisms_le_funRight (X Y : SSet.{u}) :
    geometricMorphisms X Y ≤ FunRight X Y := by
  intro d x hx
  rw [geometricMorphisms, mem_fullSubcategory_obj] at hx
  rw [mem_fullSubcategory_obj]
  intro v
  obtain ⟨f, hadj, _⟩ := hx v
  refine ⟨f, ?_⟩
  rwa [functorSimplicialSetVertexEquiv_eq_functionSpaceVertexEquiv_symm]

theorem algebraicMorphisms_le_funLeft (Y X : SSet.{u}) :
    algebraicMorphisms Y X ≤ FunLeft Y X := by
  intro d x hx
  rw [mem_fullSubcategory_obj] at hx ⊢
  intro v
  exact (hx v).1

/-- The canonical full inclusion `Fun^*(Y, X) ↪ Fun^L(Y, X)`. -/
def algebraicToFunLeft (Y X : SSet.{u}) :
    (algebraicMorphisms Y X : SSet.{u}) ⟶ (FunLeft Y X : SSet.{u}) :=
  Subcomplex.homOfLE (algebraicMorphisms_le_funLeft Y X)

/-- The canonical full inclusion `Fun_*(X, Y) ↪ Fun^R(X, Y)`. -/
def geometricToFunRight (X Y : SSet.{u}) :
    (geometricMorphisms X Y : SSet.{u}) ⟶ (FunRight X Y : SSet.{u}) :=
  Subcomplex.homOfLE (geometricMorphisms_le_funRight X Y)

@[reassoc (attr := simp)]
theorem algebraicToFunLeft_ι (Y X : SSet.{u}) :
    algebraicToFunLeft Y X ≫ (FunLeft Y X).ι = (algebraicMorphisms Y X).ι :=
  Subcomplex.homOfLE_ι (algebraicMorphisms_le_funLeft Y X)

@[reassoc (attr := simp)]
theorem geometricToFunRight_ι (X Y : SSet.{u}) :
    geometricToFunRight X Y ≫ (FunRight X Y).ι = (geometricMorphisms X Y).ι :=
  Subcomplex.homOfLE_ι (geometricMorphisms_le_funRight X Y)

/-- The underlying functor of a vertex of `geometricMorphisms X Y`. -/
@[expose]
def geometricVertexFunctor {X Y : SSet.{u}} (v : (geometricMorphisms X Y : SSet.{u}) _⦋0⦌) :
    X ⟶ Y :=
  functorSimplicialSetVertexEquiv X Y v.val

/-- The underlying functor of a vertex of `algebraicMorphisms Y X`. -/
@[expose]
def algebraicVertexFunctor {Y X : SSet.{u}} (v : (algebraicMorphisms Y X : SSet.{u}) _⦋0⦌) :
    Y ⟶ X :=
  functorSimplicialSetVertexEquiv Y X v.val

theorem isGeometricPushforward_geometricVertexFunctor {X Y : SSet.{u}}
    (v : (geometricMorphisms X Y : SSet.{u}) _⦋0⦌) :
    IsGeometricPushforward (geometricVertexFunctor v) :=
  (mem_geometricMorphisms_vertex v.val).1 v.property

theorem isAlgebraicMorphismMap_algebraicVertexFunctor {Y X : SSet.{u}}
    (v : (algebraicMorphisms Y X : SSet.{u}) _⦋0⦌) :
    IsAlgebraicMorphismMap (algebraicVertexFunctor v) :=
  (mem_algebraicMorphisms_vertex v.val).1 v.property

/-! ### HTT Remark 6.3.1.11: Antiequivalence `Fun^*(Y, X) ≃ Fun_*(X, Y)ᵒᵖ` -/

theorem op_fullSubcategory_lift {B : SSet.{u}} {P : ObjectProperty B.HomotopyCategory}
    {A : SSet.{u}} (f : A ⟶ B.op)
    (hf : ∀ x : A _⦋0⦌, SSet.opObjEquiv (f.app (op ⦋0⦌) x) ∈ (fullSubcategory B P).obj (op ⦋0⦌)) :
    ∃ g : A ⟶ (fullSubcategory B P : SSet.{u}).op,
      g ≫ SSet.opFunctor.map (fullSubcategory B P).ι = f := by
  have hmem (d : SimplexCategoryᵒᵖ) (x : A.obj d) :
      SSet.opObjEquiv (f.app d x) ∈ (fullSubcategory B P).obj d := by
    rw [mem_fullSubcategory_obj]
    intro v
    let α : d ⟶ op ⦋0⦌ := (SimplexCategory.rev.map v).op
    have hnat := ConcreteCategory.congr_hom (f.naturality α) x
    have h0 : SSet.opObjEquiv (f.app (op ⦋0⦌) (A.map α x)) =
        B.map v.op (SSet.opObjEquiv (f.app d x)) := by
      change SSet.opObjEquiv ((A.map α ≫ f.app (op ⦋0⦌)) x) = _
      rw [hnat]
      change B.map (SimplexCategory.rev.map (SimplexCategory.rev.map v)).op
        (SSet.opObjEquiv (f.app d x)) = B.map v.op (SSet.opObjEquiv (f.app d x))
      have hrev : SimplexCategory.rev.map (SimplexCategory.rev.map v) = v := by
        ext i
        exact congrArg Fin.val ((Fin.rev_rev _).trans (congrArg v.toOrderHom (Fin.rev_rev i)))
      rw [hrev]
      rfl
    have hfx := (mem_fullSubcategory_obj_zero P _).1 (hf (A.map α x))
    rwa [h0] at hfx
  refine ⟨{
    app d := ↾fun x ↦ SSet.opObjEquiv.symm ⟨SSet.opObjEquiv (f.app d x), hmem d x⟩
    naturality d e α := by
      apply ConcreteCategory.hom_ext
      intro x
      apply SSet.opObjEquiv.injective
      apply Subtype.ext
      have hnat := ConcreteCategory.congr_hom (f.naturality α) x
      exact congrArg SSet.opObjEquiv hnat
  }, by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl⟩

private theorem section_right_adjoint_at {Y X : SSet.{u}} [Y.Quasicategory] [X.Quasicategory]
    (s : (FunLeft Y X : SSet.{u}) ⟶ Paired Y X) (hs : s ≫ leftEndpoint Y X = 𝟙 _)
    (v : (FunLeft Y X : SSet.{u}) _⦋0⦌) :
    IsQuasicategoryLeftAdjoint
      (functorSimplicialSetVertexEquiv Y X v.val)
      (functorSimplicialSetVertexEquiv X Y
        (SSet.opObjEquiv ((s ≫ rightEndpoint Y X).app (op ⦋0⦌) v)).val) := by
  let q : (Paired Y X) _⦋0⦌ := s.app (op ⦋0⦌) v
  have hadj := Families.adjoint_at q.property (𝟙 (Δ[0] : SSet.{u}))
  have hql : q.val.left = SSet.yonedaEquiv.symm v := by
    rw [← leftEndpoint_app_yoneda q]
    have hv : (leftEndpoint Y X).app (op ⦋0⦌) q = v := by
      change (s ≫ leftEndpoint Y X).app (op ⦋0⦌) v = v
      rw [hs]
      rfl
    rw [hv]
  have hqr : q.val.right = SSet.yonedaEquiv.symm ((s ≫ rightEndpoint Y X).app (op ⦋0⦌) v) := by
    rw [← rightEndpoint_app_yoneda q]
    rfl
  have hleft : leftAt q.val.left (𝟙 (Δ[0] : SSet.{u})) = functorSimplicialSetVertexEquiv Y X v.val := by
    change δ₀ Y ≫ leftFamily q.val.left = _
    rw [leftFamily, ← vert_decode, hql, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hright : rightAt q.val.right (𝟙 (Δ[0] : SSet.{u})) =
      functorSimplicialSetVertexEquiv X Y
        (SSet.opObjEquiv ((s ≫ rightEndpoint Y X).app (op ⦋0⦌) v)).val := by
    let r : (Δ[0] : SSet.{u}) ⟶ (FunRight X Y : SSet.{u}).op := q.val.right
    let τ : (Δ[0] : SSet.{u}).op ⟶ functorSimplicialSet X Y :=
      SSet.opFunctor.map r ≫ (SSet.opFunctorCompOpFunctorIso.app _).hom ≫ (FunRight X Y).ι
    have hr : rightAt q.val.right (𝟙 (Δ[0] : SSet.{u})) = δ₀ X ≫ uncurry (opPoint ≫ τ) := by
      unfold rightAt
      rw [SSet.opFunctor.map_id, Category.comp_id, rightFamily, uncurry_natural_left,
        ← Category.assoc]
      have hat : atPoint X opPoint.{u} = δ₀ X ≫ (X ◁ opPoint.{u}) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [δ₀, atPoint_fst]
        · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
          have h1 : atPoint X opPoint.{u} ≫ snd X (Δ[0] : SSet.{u}).op =
              stdSimplex.isTerminalObj₀.from X ≫ opPoint.{u} :=
            CartesianMonoidalCategory.lift_snd _ _
          have h2 : δ₀ X ≫ snd X Pt = stdSimplex.isTerminalObj₀.from X :=
            stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [h1, ← Category.assoc, h2]
      rw [hat, Category.assoc, Category.assoc, ← uncurry_natural_left, ← uncurry_natural_left]
      rfl
    rw [hr, ← vert_decode (opPoint ≫ τ)]
    congr 1
    have hp0 : SSet.opObjEquiv (SSet.yonedaEquiv opPoint.{u}) =
        SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
      apply SSet.yonedaEquiv.symm.injective
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have h1 : SSet.yonedaEquiv (opPoint ≫ τ) = (SSet.opObjEquiv (SSet.yonedaEquiv r)).val := by
      change (SSet.opObjEquiv (r.app (op ⦋0⦌) (SSet.opObjEquiv (SSet.yonedaEquiv opPoint)))).val = _
      rw [hp0]
      rfl
    rw [h1]
    change (SSet.opObjEquiv (SSet.yonedaEquiv q.val.right)).val = _
    rw [hqr, Equiv.apply_symm_apply]
  rwa [hleft, hright] at hadj

theorem op_nonempty_iso_homotopyCategory {Z : SSet.{u}} [Z.Quasicategory]
    {a b : Z.op _⦋0⦌} (h : Nonempty (HomotopyCategory.mk a ≅ HomotopyCategory.mk b)) :
    Nonempty (HomotopyCategory.mk (SSet.opObjEquiv a) ≅
      HomotopyCategory.mk (SSet.opObjEquiv b)) := by
  obtain ⟨e⟩ := h
  let : Z.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  obtain ⟨k, ha, hb⟩ :=
    LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices e
  let k' : SSet.coherentIso.{u}.op ⟶ Z :=
    SSet.opFunctor.map k ≫ (SSet.opFunctorCompOpFunctorIso.app Z).hom
  have htriv : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (terminal.from SSet.coherentIso.{u}.op) := by
    let eT : (⊤_ SSet.{u}).op ≅ ⊤_ SSet.{u} :=
      (terminalIsTerminal.isTerminalObj SSet.opFunctor.{u} _).uniqueUpToIso terminalIsTerminal
    have hfac : terminal.from SSet.coherentIso.{u}.op =
        SSet.opFunctor.map (terminal.from SSet.coherentIso.{u}) ≫ eT.hom :=
      terminalIsTerminal.hom_ext _ _
    rw [hfac]
    have h1 := (LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff
      (terminal.from SSet.coherentIso.{u})).2 SSet.coherentIso.rlp_terminal_from
    intro U V i hi
    have := h1 i hi
    infer_instance
  let i01 : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ SSet.coherentIso.{u} :=
    coprod.desc (SSet.const SSet.coherentIso.x₀) (SSet.const SSet.coherentIso.x₁)
  have hi01 : Mono i01 := by
    have hj := mono_coprod_desc_const_endpoints (Δ[0] : SSet.{u}) SSet.coherentIso.{u}
      coherentIso_x₀_ne_x₁
    have hfac : i01 ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
        coprod.desc (lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const SSet.coherentIso.x₀))
          (lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const SSet.coherentIso.x₁)) := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc_assoc, coprod.inl_desc]
        exact CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
      · rw [coprod.inr_desc_assoc, coprod.inr_desc]
        exact CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [← hfac] at hj
    exact mono_of_mono i01 (lift (stdSimplex.isTerminalObj₀.from SSet.coherentIso.{u}) (𝟙 _))
  let top01 : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ SSet.coherentIso.{u}.op :=
    coprod.desc (SSet.const (SSet.opObjEquiv.symm SSet.coherentIso.x₀))
      (SSet.const (SSet.opObjEquiv.symm SSet.coherentIso.x₁))
  have sq01 : CommSq top01 i01 (terminal.from SSet.coherentIso.{u}.op)
      (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨m⟩ := (htriv _ hi01).sq_hasLift sq01 |>.exists_lift
  have hm0 : (m.l ≫ k').app (op ⦋0⦌) SSet.coherentIso.x₀ = SSet.opObjEquiv a := by
    have h := congrArg (SSet.yonedaEquiv ·) (congrArg (coprod.inl ≫ ·) m.fac_left)
    simp only [i01, top01, coprod.inl_desc_assoc, coprod.inl_desc, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at h
    change k'.app (op ⦋0⦌) (m.l.app (op ⦋0⦌) SSet.coherentIso.x₀) = SSet.opObjEquiv a
    rw [h]
    change SSet.opObjEquiv (k.app (op ⦋0⦌) SSet.coherentIso.x₀) = SSet.opObjEquiv a
    rw [ha]
  have hm1 : (m.l ≫ k').app (op ⦋0⦌) SSet.coherentIso.x₁ = SSet.opObjEquiv b := by
    have h := congrArg (SSet.yonedaEquiv ·) (congrArg (coprod.inr ≫ ·) m.fac_left)
    simp only [i01, top01, coprod.inr_desc_assoc, coprod.inr_desc, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const] at h
    change k'.app (op ⦋0⦌) (m.l.app (op ⦋0⦌) SSet.coherentIso.x₁) = SSet.opObjEquiv b
    rw [h]
    change SSet.opObjEquiv (k.app (op ⦋0⦌) SSet.coherentIso.x₁) = SSet.opObjEquiv b
    rw [hb]
  let : IsIso (HomotopyCategory.homMk (SSet.coherentIso.hom.map (m.l ≫ k'))) :=
    (isIso_homMk_iff_nonempty_invStruct _).2
      ⟨(SSet.coherentIso.invStructHom.map (m.l ≫ k')).ofEq rfl⟩
  exact ⟨eqToIso (congrArg HomotopyCategory.mk hm0.symm) ≪≫
    asIso (HomotopyCategory.homMk (SSet.coherentIso.hom.map (m.l ≫ k'))) ≪≫
    eqToIso (congrArg HomotopyCategory.mk hm1)⟩

private theorem isFullyFaithful_of_comp_right {A B C : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (f : A ⟶ B) (g : B ⟶ C)
    (hfg : SimplicialMap.IsFullyFaithful (f ≫ g)) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful f := by
  apply (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory f).2
  intro x y
  let : IsIso (toSimplicialGeometricHomotopyCategory.map
      (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso (f ≫ g) (x := x) (y := y) rfl rfl)) :=
    (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory (f ≫ g)).1 hfg x y
  let : IsIso (toSimplicialGeometricHomotopyCategory.map
      (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso g
        (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl)) :=
    (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory g).1 hg _ _
  have he : toSimplicialGeometricHomotopyCategory.map
        (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
          coherentRealization coherentRealizationObjectsIso f (x := x) (y := y) rfl rfl) ≫
      toSimplicialGeometricHomotopyCategory.map
        (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
          coherentRealization coherentRealizationObjectsIso g
          (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) =
      toSimplicialGeometricHomotopyCategory.map
        (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
          coherentRealization coherentRealizationObjectsIso (f ≫ g) (x := x) (y := y) rfl rfl) := by
    rw [← Functor.map_comp]
    exact congrArg toSimplicialGeometricHomotopyCategory.map
      (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap_comp
        coherentRealization coherentRealizationObjectsIso (f := f) (g := g) (h := f ≫ g)
        rfl rfl rfl rfl rfl rfl rfl)
  have hcomp : IsIso
      (toSimplicialGeometricHomotopyCategory.map
          (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
            coherentRealization coherentRealizationObjectsIso f (x := x) (y := y) rfl rfl) ≫
        toSimplicialGeometricHomotopyCategory.map
          (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
            coherentRealization coherentRealizationObjectsIso g
            (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl)) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (toSimplicialGeometricHomotopyCategory.map
      (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso g
        (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl))

private theorem isFullyFaithful_comp_of {A B C : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (f : A ⟶ B) (g : B ⟶ C)
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  apply (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory (f ≫ g)).2
  intro x y
  let : IsIso (toSimplicialGeometricHomotopyCategory.map
      (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso f (x := x) (y := y) rfl rfl)) :=
    (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory f).1 hf x y
  let : IsIso (toSimplicialGeometricHomotopyCategory.map
      (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
        coherentRealization coherentRealizationObjectsIso g
        (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl)) :=
    (SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory g).1 hg _ _
  have he : toSimplicialGeometricHomotopyCategory.map
        (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
          coherentRealization coherentRealizationObjectsIso f (x := x) (y := y) rfl rfl) ≫
      toSimplicialGeometricHomotopyCategory.map
        (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
          coherentRealization coherentRealizationObjectsIso g
          (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl) =
      toSimplicialGeometricHomotopyCategory.map
        (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap
          coherentRealization coherentRealizationObjectsIso (f ≫ g) (x := x) (y := y) rfl rfl) := by
    rw [← Functor.map_comp]
    exact congrArg toSimplicialGeometricHomotopyCategory.map
      (LeanFormalizations.Quasicategories.RightMappingComparison.realizedHomMap_comp
        coherentRealization coherentRealizationObjectsIso (f := f) (g := g) (h := f ≫ g)
        rfl rfl rfl rfl rfl rfl rfl)
  rw [← he]
  infer_instance

private theorem isFullyFaithful_algebraicToFunLeft (Y X : SSet.{u}) [X.Quasicategory] :
    SimplicialMap.IsFullyFaithful (algebraicToFunLeft Y X) := by
  let : (functorSimplicialSet Y X).Quasicategory := functorSimplicialSet_quasicategory Y X
  let : (FunLeft Y X : SSet.{u}).Quasicategory := leftQuasicategory
  let : (algebraicMorphisms Y X : SSet.{u}).Quasicategory := algebraicMorphisms_quasicategory Y X
  apply isFullyFaithful_of_comp_right (algebraicToFunLeft Y X) (FunLeft Y X).ι
  · rw [algebraicToFunLeft_ι]
    exact isFullyFaithful_fullSubcategory_ι _
  · exact isFullyFaithful_fullSubcategory_ι _

private theorem isFullyFaithful_geometricToFunRight (X Y : SSet.{u}) [Y.Quasicategory] :
    SimplicialMap.IsFullyFaithful (geometricToFunRight X Y) := by
  let : (functorSimplicialSet X Y).Quasicategory := functorSimplicialSet_quasicategory X Y
  let : (FunRight X Y : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (geometricMorphisms X Y : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory X Y
  apply isFullyFaithful_of_comp_right (geometricToFunRight X Y) (FunRight X Y).ι
  · rw [geometricToFunRight_ι]
    exact isFullyFaithful_fullSubcategory_ι _
  · exact isFullyFaithful_fullSubcategory_ι _

/-- Arbitrary-quasicategory form of HTT Remark 6.3.1.11. Restricting any section of
`Paired Y X ⟶ FunLeft Y X` (HTT Proposition 5.2.6.2) to the full subcategory of algebraic
morphisms induces a
categorical equivalence `Fun^*(Y, X) ⟶ Fun_*(X, Y)ᵒᵖ` pairing each algebraic morphism
with its right adjoint geometric morphism. -/
theorem exists_algebraicToGeometricEquivalence_of_section {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory]
    (s : (FunLeft Y X : SSet.{u}) ⟶ Paired Y X) (hs : s ≫ leftEndpoint Y X = 𝟙 _) :
    ∃ Φ : (algebraicMorphisms Y X : SSet.{u}) ⟶ (geometricMorphisms X Y : SSet.{u}).op,
      Φ ≫ SSet.opFunctor.map (geometricToFunRight X Y) =
        algebraicToFunLeft Y X ≫ s ≫ rightEndpoint Y X ∧
      SSet.categoricalEquivalences Φ ∧
      ∀ v : (algebraicMorphisms Y X : SSet.{u}) _⦋0⦌,
        IsQuasicategoryLeftAdjoint (algebraicVertexFunctor v)
          (geometricVertexFunctor (SSet.opObjEquiv (Φ.app (op ⦋0⦌) v))) := by
  let : (functorSimplicialSet Y X).Quasicategory := functorSimplicialSet_quasicategory Y X
  let : (functorSimplicialSet X Y).Quasicategory := functorSimplicialSet_quasicategory X Y
  let : (FunLeft Y X : SSet.{u}).Quasicategory := leftQuasicategory
  let : (FunRight X Y : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let : (FunRight X Y : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let : (algebraicMorphisms Y X : SSet.{u}).Quasicategory := algebraicMorphisms_quasicategory Y X
  let : (geometricMorphisms X Y : SSet.{u}).Quasicategory := geometricMorphisms_quasicategory X Y
  let : (geometricMorphisms X Y : SSet.{u}).op.Quasicategory := HigherToposTheory.quasicategory_op
  let F : (FunLeft Y X : SSet.{u}) ⟶ (FunRight X Y : SSet.{u}).op := s ≫ rightEndpoint Y X
  -- Both endpoint projections are trivial Kan fibrations, so any section `s` of the left one
  -- composes with the right one to a categorical equivalence.
  have heq : SSet.categoricalEquivalences F := by
    have hl : SSet.categoricalEquivalences (leftEndpoint Y X) :=
      SSet.categoricalEquivalence_of_rlp_monomorphisms TwistedAttachment.endpointFibrations.1
    have hr : SSet.categoricalEquivalences (rightEndpoint Y X) :=
      SSet.categoricalEquivalence_of_rlp_monomorphisms TwistedAttachment.endpointFibrations.2
    exact SSet.categoricalEquivalences.comp_mem s (rightEndpoint Y X)
      (SSet.categoricalEquivalences.of_postcomp s (leftEndpoint Y X) hl
        (hs.symm ▸ SSet.categoricalEquivalences.id_mem _)) hr
  let fBase : (algebraicMorphisms Y X : SSet.{u}) ⟶ (functorSimplicialSet X Y).op :=
    algebraicToFunLeft Y X ≫ F ≫ SSet.opFunctor.map (FunRight X Y).ι
  have hLand : ∀ v : (algebraicMorphisms Y X : SSet.{u}) _⦋0⦌,
      SSet.opObjEquiv (fBase.app (op ⦋0⦌) v) ∈ (geometricMorphisms X Y).obj (op ⦋0⦌) := by
    intro v
    rw [mem_geometricMorphisms_vertex]
    exact ⟨algebraicVertexFunctor v,
      section_right_adjoint_at s hs ((algebraicToFunLeft Y X).app (op ⦋0⦌) v),
      (isAlgebraicMorphismMap_algebraicVertexFunctor v).2⟩
  obtain ⟨Φ, hΦbase⟩ : ∃ Φ : (algebraicMorphisms Y X : SSet.{u}) ⟶
      (geometricMorphisms X Y : SSet.{u}).op,
      Φ ≫ SSet.opFunctor.map (geometricMorphisms X Y).ι = fBase :=
    op_fullSubcategory_lift fBase hLand
  have hΦ : Φ ≫ SSet.opFunctor.map (geometricToFunRight X Y) = algebraicToFunLeft Y X ≫ F := by
    let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    have : Mono (SSet.opFunctor.map (FunRight X Y).ι) := Functor.map_mono SSet.opFunctor _
    apply (cancel_mono (SSet.opFunctor.map (FunRight X Y).ι)).1
    rw [Category.assoc, ← SSet.opFunctor.map_comp, geometricToFunRight_ι]
    exact hΦbase
  have hPair : ∀ v : (algebraicMorphisms Y X : SSet.{u}) _⦋0⦌,
      IsQuasicategoryLeftAdjoint (algebraicVertexFunctor v)
        (geometricVertexFunctor (SSet.opObjEquiv (Φ.app (op ⦋0⦌) v))) := by
    intro v
    have hEq := congrArg (fun k : (algebraicMorphisms Y X : SSet.{u}) ⟶
      (functorSimplicialSet X Y).op ↦ SSet.opObjEquiv (k.app (op ⦋0⦌) v)) hΦbase
    change (SSet.opObjEquiv (Φ.app (op ⦋0⦌) v)).val =
      (SSet.opObjEquiv (F.app (op ⦋0⦌) ((algebraicToFunLeft Y X).app (op ⦋0⦌) v))).val at hEq
    have hadj := section_right_adjoint_at s hs ((algebraicToFunLeft Y X).app (op ⦋0⦌) v)
    change IsQuasicategoryLeftAdjoint (algebraicVertexFunctor v)
      (functorSimplicialSetVertexEquiv X Y
        (SSet.opObjEquiv (F.app (op ⦋0⦌) ((algebraicToFunLeft Y X).app (op ⦋0⦌) v))).val) at hadj
    rwa [← hEq] at hadj
  have hFF_F : SimplicialMap.IsFullyFaithful F :=
    (SimplicialMap.isGeometricEquivalence_iff F).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).2 heq) |>.1
  have hES_F : (mapHomotopyCategory F).EssSurj :=
    (SimplicialMap.isGeometricEquivalence_iff F).1
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences F).2 heq) |>.2
  have hFF_alg := isFullyFaithful_algebraicToFunLeft Y X
  have hFF_geom_op := SimplicialMap.isFullyFaithful_op (isFullyFaithful_geometricToFunRight X Y)
  have hFF_Φ : SimplicialMap.IsFullyFaithful Φ := by
    apply isFullyFaithful_of_comp_right Φ (SSet.opFunctor.map (geometricToFunRight X Y))
    · rw [hΦ]
      exact isFullyFaithful_comp_of _ _ hFF_alg hFF_F
    · exact hFF_geom_op
  have hES_Φ : (mapHomotopyCategory Φ).EssSurj := ⟨fun y ↦ by
    induction y using HomotopyCategory.rec with
    | mk y =>
      let yR : (FunRight X Y : SSet.{u}).op _⦋0⦌ :=
        (SSet.opFunctor.map (geometricToFunRight X Y)).app (op ⦋0⦌) y
      obtain ⟨xL, ⟨iso⟩⟩ := hES_F.mem_essImage (HomotopyCategory.mk yR)
      induction xL using HomotopyCategory.rec with
      | mk xL =>
        have hadj_xL := section_right_adjoint_at s hs xL
        have hHomR : AreHomotopic
            (functorSimplicialSetVertexEquiv X Y (SSet.opObjEquiv (F.app (op ⦋0⦌) xL)).val)
            (geometricVertexFunctor (SSet.opObjEquiv y)) := by
          have iso2 : HomotopyCategory.mk
              ((SSet.opFunctor.map (FunRight X Y).ι).app (op ⦋0⦌) (F.app (op ⦋0⦌) xL)) ≅
              HomotopyCategory.mk
                ((SSet.opFunctor.map (FunRight X Y).ι).app (op ⦋0⦌) yR) :=
            (mapHomotopyCategory (SSet.opFunctor.map (FunRight X Y).ι)).mapIso iso
          obtain ⟨iso3⟩ := op_nonempty_iso_homotopyCategory ⟨iso2⟩
          change Nonempty (HomotopyCategory.mk
              ((functorSimplicialSetVertexEquiv X Y).symm
                (functorSimplicialSetVertexEquiv X Y (SSet.opObjEquiv (F.app (op ⦋0⦌) xL)).val)) ≅
            HomotopyCategory.mk
              ((functorSimplicialSetVertexEquiv X Y).symm
                (geometricVertexFunctor (SSet.opObjEquiv y))))
          simp only [Equiv.symm_apply_apply, geometricVertexFunctor]
          exact ⟨iso3⟩
        obtain ⟨f', hadj', hlex'⟩ := isGeometricPushforward_geometricVertexFunctor (SSet.opObjEquiv y)
        have hadj_y : IsQuasicategoryLeftAdjoint
            (functorSimplicialSetVertexEquiv Y X xL.val)
            (geometricVertexFunctor (SSet.opObjEquiv y)) :=
          hadj_xL.of_areHomotopic_right hHomR
        have hHomL : AreHomotopic f' (functorSimplicialSetVertexEquiv Y X xL.val) :=
          hadj'.areHomotopic_leftAdjoint_of_universe hadj_y
        have hlex_xL : IsLeftExact (functorSimplicialSetVertexEquiv Y X xL.val) :=
          hlex'.of_homotopic hHomL
        let xAlg : (algebraicMorphisms Y X : SSet.{u}) _⦋0⦌ :=
          ⟨xL.val, (mem_algebraicMorphisms_vertex xL.val).2 ⟨⟨_, hadj_y⟩, hlex_xL⟩⟩
        have hxAlg : (algebraicToFunLeft Y X).app (op ⦋0⦌) xAlg = xL := Subtype.ext rfl
        have hΦx : (SSet.opFunctor.map (geometricToFunRight X Y)).app (op ⦋0⦌) (Φ.app (op ⦋0⦌) xAlg) =
            F.app (op ⦋0⦌) xL := by
          have := congrArg (fun k : (algebraicMorphisms Y X : SSet.{u}) ⟶
            (FunRight X Y : SSet.{u}).op ↦ k.app (op ⦋0⦌) xAlg) hΦ
          simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, hxAlg] using this
        obtain ⟨ff⟩ := hFF_geom_op.ordinary
        let isoPre : (mapHomotopyCategory (SSet.opFunctor.map (geometricToFunRight X Y))).obj
            (HomotopyCategory.mk (Φ.app (op ⦋0⦌) xAlg)) ≅
            (mapHomotopyCategory (SSet.opFunctor.map (geometricToFunRight X Y))).obj
              (HomotopyCategory.mk y) :=
          eqToIso (congrArg HomotopyCategory.mk hΦx) ≪≫ iso
        exact ⟨HomotopyCategory.mk xAlg, ⟨ff.preimageIso isoPre⟩⟩⟩
  have hCatEq : SSet.categoricalEquivalences Φ :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ).1
      ((SimplicialMap.isGeometricEquivalence_iff Φ).2 ⟨hFF_Φ, hES_Φ⟩)
  exact ⟨Φ, hΦ, hCatEq, hPair⟩

/-- **HTT Remark 6.3.1.11.** For any quasicategories `X` and `Y`, there exists a
categorical equivalence `Fun^*(Y, X) ⟶ Fun_*(X, Y)ᵒᵖ`. -/
theorem exists_algebraicToGeometricEquivalence (X Y : SSet.{u})
    [X.Quasicategory] [Y.Quasicategory] :
    ∃ Φ : (algebraicMorphisms Y X : SSet.{u}) ⟶ (geometricMorphisms X Y : SSet.{u}).op,
      SSet.categoricalEquivalences Φ := by
  let B := (⊥ : (FunLeft Y X : SSet.{u}).Subcomplex)
  obtain ⟨s, hs, _, heq⟩ := TwistedAttachment.relativeComparison B.ι
    (Subcomplex.isInitialBot.to (Paired Y X)) (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨Φ, _, hΦ, _⟩ := exists_algebraicToGeometricEquivalence_of_section s hs heq
  exact ⟨Φ, hΦ⟩

/-! ### Internal composition maps for HTT Proposition 6.3.4.9 -/

/-- Internal composition of functor simplicial sets
`Fun(A, B) × Fun(B, C) ⟶ Fun(A, C)`. -/
@[expose] def internalComp (A B C : SSet.{u}) :
    functorSimplicialSet A B ⊗ functorSimplicialSet B C ⟶ functorSimplicialSet A C :=
  curry (lift
    (lift (fst A _) (snd A _ ≫ fst _ _) ≫ (ihom.ev A).app B)
    (snd A _ ≫ snd _ _) ≫ (ihom.ev B).app C)

theorem yonedaEquiv_lift_symm {A B : SSet.{u}} (a : A _⦋0⦌) (b : B _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b)) = (a, b) := by
  let p : (Δ[0] : SSet.{u}) ⟶ A ⊗ B := lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b)
  apply Prod.ext
  · have h1 : (SSet.yonedaEquiv p).1 = SSet.yonedaEquiv (p ≫ fst A B) :=
      (SSet.yonedaEquiv_comp p (fst A B)).symm
    rw [h1, CartesianMonoidalCategory.lift_fst, Equiv.apply_symm_apply]
  · have h2 : (SSet.yonedaEquiv p).2 = SSet.yonedaEquiv (p ≫ snd A B) :=
      (SSet.yonedaEquiv_comp p (snd A B)).symm
    rw [h2, CartesianMonoidalCategory.lift_snd, Equiv.apply_symm_apply]

/-- Vertex action of internal composition: `(f, g) ↦ f ≫ g`. -/
theorem internalComp_vertex {A B C : SSet.{u}}
    (x : (functorSimplicialSet A B) _⦋0⦌) (y : (functorSimplicialSet B C) _⦋0⦌) :
    functorSimplicialSetVertexEquiv A C ((internalComp A B C).app (op ⦋0⦌) (x, y)) =
      functorSimplicialSetVertexEquiv A B x ≫ functorSimplicialSetVertexEquiv B C y := by
  let p : (Δ[0] : SSet.{u}) ⟶ functorSimplicialSet A B ⊗ functorSimplicialSet B C :=
    lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)
  have hp : SSet.yonedaEquiv p = (x, y) := yonedaEquiv_lift_symm x y
  have h1 : (internalComp A B C).app (op ⦋0⦌) (x, y) =
      SSet.yonedaEquiv (p ≫ internalComp A B C) := by
    rw [SSet.yonedaEquiv_comp, hp]
  rw [h1, vert_decode, internalComp, uncurry_natural_left, uncurry_curry]
  have hFx : δ₀ A ≫ (A ◁ SSet.yonedaEquiv.symm x) ≫ (ihom.ev A).app B =
      functorSimplicialSetVertexEquiv A B x := by
    rw [← uncurry_eq, ← vert_decode]
    exact congrArg (functorSimplicialSetVertexEquiv A B) (Equiv.apply_symm_apply _ x)
  have hFy : δ₀ B ≫ (B ◁ SSet.yonedaEquiv.symm y) ≫ (ihom.ev B).app C =
      functorSimplicialSetVertexEquiv B C y := by
    rw [← uncurry_eq, ← vert_decode]
    exact congrArg (functorSimplicialSetVertexEquiv B C) (Equiv.apply_symm_apply _ y)
  have hA : (δ₀ A ≫ (A ◁ p)) ≫ lift (fst A _) (snd A _ ≫ fst _ _) =
      δ₀ A ≫ (A ◁ SSet.yonedaEquiv.symm x) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.whiskerLeft_fst, Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_fst]
    · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.lift_snd,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc, CartesianMonoidalCategory.lift_fst,
        Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
  have hB : (δ₀ A ≫ (A ◁ p)) ≫ snd A _ ≫ snd _ _ =
      functorSimplicialSetVertexEquiv A B x ≫ δ₀ B ≫ (B ◁ SSet.yonedaEquiv.symm y) ≫
        snd B (functorSimplicialSet B C) := by
    have ht : δ₀ A ≫ snd A (Δ[0] : SSet.{u}) =
        functorSimplicialSetVertexEquiv A B x ≫ δ₀ B ≫ snd B (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.whiskerLeft_snd]
    simpa only [Category.assoc] using congrArg (· ≫ SSet.yonedaEquiv.symm y) ht
  have hTop : (δ₀ A ≫ (A ◁ p)) ≫
      lift (lift (fst A _) (snd A _ ≫ fst _ _) ≫ (ihom.ev A).app B)
        (snd A _ ≫ snd _ _) =
      functorSimplicialSetVertexEquiv A B x ≫ δ₀ B ≫ (B ◁ SSet.yonedaEquiv.symm y) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc, hA,
        Category.assoc, hFx]
      change functorSimplicialSetVertexEquiv A B x =
        (functorSimplicialSetVertexEquiv A B x ≫ δ₀ B ≫ (B ◁ SSet.yonedaEquiv.symm y)) ≫
          fst B (functorSimplicialSet B C)
      rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
        δ₀, atPoint_fst, Category.comp_id]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hB]
      change functorSimplicialSetVertexEquiv A B x ≫ δ₀ B ≫ (B ◁ SSet.yonedaEquiv.symm y) ≫
          snd B (functorSimplicialSet B C) =
        (functorSimplicialSetVertexEquiv A B x ≫ δ₀ B ≫ (B ◁ SSet.yonedaEquiv.symm y)) ≫
          snd B (functorSimplicialSet B C)
      simp only [Category.assoc]
  rw [← Category.assoc, ← Category.assoc (δ₀ A ≫ (A ◁ p)) (lift _ _) ((ihom.ev B).app C), hTop,
    Category.assoc, Category.assoc, hFy]

private theorem app_zero_lift_pair_comp {K L A B C : SSet.{u}}
    (u : K ⟶ A) (v : L ⟶ B) (w : A ⊗ B ⟶ C) (k : K _⦋0⦌) (l : L _⦋0⦌) :
    (lift (fst K L ≫ u) (snd K L ≫ v) ≫ w).app (op ⦋0⦌) (k, l) =
      w.app (op ⦋0⦌) (u.app (op ⦋0⦌) k, v.app (op ⦋0⦌) l) := by
  let p : (Δ[0] : SSet.{u}) ⟶ K ⊗ L := lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm l)
  have hp : SSet.yonedaEquiv p = (k, l) := yonedaEquiv_lift_symm k l
  have h1 : p ≫ lift (fst K L ≫ u) (snd K L ≫ v) =
      lift (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) k))
        (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) l)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h2 : SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) k))
      (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) l))) = (u.app (op ⦋0⦌) k, v.app (op ⦋0⦌) l) :=
    yonedaEquiv_lift_symm _ _
  calc
    (lift (fst K L ≫ u) (snd K L ≫ v) ≫ w).app (op ⦋0⦌) (k, l)
      = SSet.yonedaEquiv (p ≫ lift (fst K L ≫ u) (snd K L ≫ v) ≫ w) := by
        rw [SSet.yonedaEquiv_comp, hp]
    _ = SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) k))
          (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) l)) ≫ w) := by
        rw [← Category.assoc, h1]
    _ = w.app (op ⦋0⦌) (u.app (op ⦋0⦌) k, v.app (op ⦋0⦌) l) := by
        rw [SSet.yonedaEquiv_comp, h2]

private theorem app_zero_lift_swap_comp {K L A B C : SSet.{u}}
    (u : L ⟶ A) (v : K ⟶ B) (w : A ⊗ B ⟶ C) (k : K _⦋0⦌) (l : L _⦋0⦌) :
    (lift (snd K L ≫ u) (fst K L ≫ v) ≫ w).app (op ⦋0⦌) (k, l) =
      w.app (op ⦋0⦌) (u.app (op ⦋0⦌) l, v.app (op ⦋0⦌) k) := by
  let p : (Δ[0] : SSet.{u}) ⟶ K ⊗ L := lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm l)
  have hp : SSet.yonedaEquiv p = (k, l) := yonedaEquiv_lift_symm k l
  have h1 : p ≫ lift (snd K L ≫ u) (fst K L ≫ v) =
      lift (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) l))
        (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) k)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
        CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h2 : SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) l))
      (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) k))) = (u.app (op ⦋0⦌) l, v.app (op ⦋0⦌) k) :=
    yonedaEquiv_lift_symm _ _
  calc
    (lift (snd K L ≫ u) (fst K L ≫ v) ≫ w).app (op ⦋0⦌) (k, l)
      = SSet.yonedaEquiv (p ≫ lift (snd K L ≫ u) (fst K L ≫ v) ≫ w) := by
        rw [SSet.yonedaEquiv_comp, hp]
    _ = SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) l))
          (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) k)) ≫ w) := by
        rw [← Category.assoc, h1]
    _ = w.app (op ⦋0⦌) (u.app (op ⦋0⦌) l, v.app (op ⦋0⦌) k) := by
        rw [SSet.yonedaEquiv_comp, h2]

private theorem yoneda_comp_delta_whisker {K L : SSet.{u}} (k : K _⦋0⦌) (l : L _⦋0⦌) :
    SSet.yonedaEquiv.symm k ≫ δ₀ K ≫ (K ◁ SSet.yonedaEquiv.symm l) =
      lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm l) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
      δ₀, atPoint_fst, Category.comp_id, CartesianMonoidalCategory.lift_fst]
  · rw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd]
    have ht : (SSet.yonedaEquiv.symm k ≫ δ₀ K) ≫ snd K Pt = 𝟙 (Δ[0] : SSet.{u}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← Category.assoc, ← Category.assoc, ht, Category.id_comp]

/-- Postcomposition in geometric morphisms:
given `e : K ⟶ Fun_*(M, X)`, induces `Fun_*(Y, M) ⟶ Fun(K, Fun_*(Y, X))`
(HTT Proposition 6.3.4.9). -/
@[expose] def geometricPostcomposition {K M X : SSet.{u}}
    (e : K ⟶ (geometricMorphisms M X : SSet.{u})) (Y : SSet.{u}) :
    (geometricMorphisms Y M : SSet.{u}) ⟶
      functorSimplicialSet K (geometricMorphisms Y X : SSet.{u}) :=
  let raw : K ⊗ (geometricMorphisms Y M : SSet.{u}) ⟶ functorSimplicialSet Y X :=
    lift (snd K _ ≫ (geometricMorphisms Y M).ι)
      (fst K _ ≫ e ≫ (geometricMorphisms M X).ι) ≫ internalComp Y M X
  have hRange : Subcomplex.range raw ≤ geometricMorphisms Y X := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨k, f⟩
    have hraw : raw.app (op ⦋0⦌) (k, f) =
        (internalComp Y M X).app (op ⦋0⦌) (f.val, (e.app (op ⦋0⦌) k).val) :=
      app_zero_lift_swap_comp (geometricMorphisms Y M).ι (e ≫ (geometricMorphisms M X).ι)
        (internalComp Y M X) k f
    change IsGeometricPushforward (functorSimplicialSetVertexEquiv Y X (raw.app (op ⦋0⦌) (k, f)))
    rw [hraw, internalComp_vertex]
    exact (isGeometricPushforward_geometricVertexFunctor f).comp
      (isGeometricPushforward_geometricVertexFunctor (e.app (op ⦋0⦌) k))
  curry (Subcomplex.lift raw hRange)

/-- Precomposition in algebraic morphisms:
given `eL : K ⟶ Fun^*(X, M)`, induces `Fun^*(M, Y) ⟶ Fun(K, Fun^*(X, Y))`. -/
@[expose] def algebraicPrecomposition {K X M : SSet.{u}}
    (eL : K ⟶ (algebraicMorphisms X M : SSet.{u})) (Y : SSet.{u}) :
    (algebraicMorphisms M Y : SSet.{u}) ⟶
      functorSimplicialSet K (algebraicMorphisms X Y : SSet.{u}) :=
  let raw : K ⊗ (algebraicMorphisms M Y : SSet.{u}) ⟶ functorSimplicialSet X Y :=
    lift (fst K _ ≫ eL ≫ (algebraicMorphisms X M).ι)
      (snd K _ ≫ (algebraicMorphisms M Y).ι) ≫ internalComp X M Y
  have hRange : Subcomplex.range raw ≤ algebraicMorphisms X Y := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨k, f⟩
    have hraw : raw.app (op ⦋0⦌) (k, f) =
        (internalComp X M Y).app (op ⦋0⦌) ((eL.app (op ⦋0⦌) k).val, f.val) :=
      app_zero_lift_pair_comp (eL ≫ (algebraicMorphisms X M).ι) (algebraicMorphisms M Y).ι
        (internalComp X M Y) k f
    change IsAlgebraicMorphismMap (functorSimplicialSetVertexEquiv X Y (raw.app (op ⦋0⦌) (k, f)))
    rw [hraw, internalComp_vertex]
    exact (isAlgebraicMorphismMap_algebraicVertexFunctor (eL.app (op ⦋0⦌) k)).comp
      (isAlgebraicMorphismMap_algebraicVertexFunctor f)
  curry (Subcomplex.lift raw hRange)

/-- Vertex evaluation of `geometricPostcomposition`: evaluating at `k : K₀` sends `f`
to `f ≫ e(k)`. -/
theorem geometricPostcomposition_eval {K M X : SSet.{u}}
    (e : K ⟶ (geometricMorphisms M X : SSet.{u})) (Y : SSet.{u})
    (f : (geometricMorphisms Y M : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌) :
    geometricVertexFunctor
      ((functorSimplicialSetVertexEquiv K (geometricMorphisms Y X : SSet.{u})
        ((geometricPostcomposition e Y).app (op ⦋0⦌) f)).app (op ⦋0⦌) k) =
      geometricVertexFunctor f ≫ geometricVertexFunctor (e.app (op ⦋0⦌) k) := by
  let g := (geometricPostcomposition e Y).app (op ⦋0⦌) f
  have hval : ((functorSimplicialSetVertexEquiv K (geometricMorphisms Y X : SSet.{u}) g).app
      (op ⦋0⦌) k).val =
      (internalComp Y M X).app (op ⦋0⦌) (f.val, (e.app (op ⦋0⦌) k).val) := by
    have h1 : SSet.yonedaEquiv.symm g = SSet.yonedaEquiv.symm f ≫ geometricPostcomposition e Y := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have h2 : functorSimplicialSetVertexEquiv K (geometricMorphisms Y X : SSet.{u}) g =
        δ₀ K ≫ (K ◁ SSet.yonedaEquiv.symm f) ≫ uncurry (geometricPostcomposition e Y) := by
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv g, vert_decode, h1, uncurry_natural_left]
    rw [h2]
    have h3 : uncurry (geometricPostcomposition e Y) ≫ (geometricMorphisms Y X).ι =
        lift (snd K _ ≫ (geometricMorphisms Y M).ι)
          (fst K _ ≫ e ≫ (geometricMorphisms M X).ι) ≫ internalComp Y M X := by
      unfold geometricPostcomposition
      rw [uncurry_curry, Subcomplex.lift_ι]
    have hp : SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm f)) = (k, f) :=
      yonedaEquiv_lift_symm k f
    calc
      ((δ₀ K ≫ (K ◁ SSet.yonedaEquiv.symm f) ≫ uncurry (geometricPostcomposition e Y)) ≫
          (geometricMorphisms Y X).ι).app (op ⦋0⦌) k
        = SSet.yonedaEquiv (SSet.yonedaEquiv.symm k ≫
            (δ₀ K ≫ (K ◁ SSet.yonedaEquiv.symm f) ≫ uncurry (geometricPostcomposition e Y)) ≫
            (geometricMorphisms Y X).ι) := by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      _ = SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm f) ≫
            lift (snd K _ ≫ (geometricMorphisms Y M).ι)
              (fst K _ ≫ e ≫ (geometricMorphisms M X).ι) ≫ internalComp Y M X) := by
          rw [Category.assoc, Category.assoc, h3, ← Category.assoc _ (K ◁ _),
            ← Category.assoc (SSet.yonedaEquiv.symm k), yoneda_comp_delta_whisker]
          rfl
      _ = (internalComp Y M X).app (op ⦋0⦌) (f.val, (e.app (op ⦋0⦌) k).val) := by
          rw [SSet.yonedaEquiv_comp, hp]
          exact app_zero_lift_swap_comp (geometricMorphisms Y M).ι (e ≫ (geometricMorphisms M X).ι)
            (internalComp Y M X) k f
  change functorSimplicialSetVertexEquiv Y X _ = _
  rw [hval, internalComp_vertex]
  rfl

/-- Vertex evaluation of `algebraicPrecomposition`: evaluating at `k : K₀` sends `f`
to `eL(k) ≫ f`. -/
theorem algebraicPrecomposition_eval {K X M : SSet.{u}}
    (eL : K ⟶ (algebraicMorphisms X M : SSet.{u})) (Y : SSet.{u})
    (f : (algebraicMorphisms M Y : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌) :
    algebraicVertexFunctor
      ((functorSimplicialSetVertexEquiv K (algebraicMorphisms X Y : SSet.{u})
        ((algebraicPrecomposition eL Y).app (op ⦋0⦌) f)).app (op ⦋0⦌) k) =
      algebraicVertexFunctor (eL.app (op ⦋0⦌) k) ≫ algebraicVertexFunctor f := by
  let g := (algebraicPrecomposition eL Y).app (op ⦋0⦌) f
  have hval : ((functorSimplicialSetVertexEquiv K (algebraicMorphisms X Y : SSet.{u}) g).app
      (op ⦋0⦌) k).val =
      (internalComp X M Y).app (op ⦋0⦌) ((eL.app (op ⦋0⦌) k).val, f.val) := by
    have h1 : SSet.yonedaEquiv.symm g = SSet.yonedaEquiv.symm f ≫ algebraicPrecomposition eL Y := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have h2 : functorSimplicialSetVertexEquiv K (algebraicMorphisms X Y : SSet.{u}) g =
        δ₀ K ≫ (K ◁ SSet.yonedaEquiv.symm f) ≫ uncurry (algebraicPrecomposition eL Y) := by
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv g, vert_decode, h1, uncurry_natural_left]
    rw [h2]
    have h3 : uncurry (algebraicPrecomposition eL Y) ≫ (algebraicMorphisms X Y).ι =
        lift (fst K _ ≫ eL ≫ (algebraicMorphisms X M).ι)
          (snd K _ ≫ (algebraicMorphisms M Y).ι) ≫ internalComp X M Y := by
      unfold algebraicPrecomposition
      rw [uncurry_curry, Subcomplex.lift_ι]
    have hp : SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm f)) = (k, f) :=
      yonedaEquiv_lift_symm k f
    calc
      ((δ₀ K ≫ (K ◁ SSet.yonedaEquiv.symm f) ≫ uncurry (algebraicPrecomposition eL Y)) ≫
          (algebraicMorphisms X Y).ι).app (op ⦋0⦌) k
        = SSet.yonedaEquiv (SSet.yonedaEquiv.symm k ≫
            (δ₀ K ≫ (K ◁ SSet.yonedaEquiv.symm f) ≫ uncurry (algebraicPrecomposition eL Y)) ≫
            (algebraicMorphisms X Y).ι) := by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      _ = SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm k) (SSet.yonedaEquiv.symm f) ≫
            lift (fst K _ ≫ eL ≫ (algebraicMorphisms X M).ι)
              (snd K _ ≫ (algebraicMorphisms M Y).ι) ≫ internalComp X M Y) := by
          rw [Category.assoc, Category.assoc, h3, ← Category.assoc _ (K ◁ _),
            ← Category.assoc (SSet.yonedaEquiv.symm k), yoneda_comp_delta_whisker]
      _ = (internalComp X M Y).app (op ⦋0⦌) ((eL.app (op ⦋0⦌) k).val, f.val) := by
          rw [SSet.yonedaEquiv_comp, hp]
          exact app_zero_lift_pair_comp (eL ≫ (algebraicMorphisms X M).ι)
            (algebraicMorphisms M Y).ι (internalComp X M Y) k f
  change functorSimplicialSetVertexEquiv X Y _ = _
  rw [hval, internalComp_vertex]
  rfl

end

end HigherToposTheory
