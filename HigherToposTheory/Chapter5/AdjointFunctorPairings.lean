module

public import HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams
public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits
public import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import all HigherToposTheory.Chapter5.PrintedYonedaMapping

/-!
# Naturality of the comparison of left and right adjoints

This file proves HTT Remark 5.2.6.4. For ∞-categories `C` and `D`, let `E` be the full subcategory
`BirepresentableDiagrams C D` of `Fun(C × Dᵒᵖ, spaces)` on the diagrams `G` such that every
`G(c, -)` is representable and every `G(-, d)` is corepresentable. There are two functors into `E`:

- `rightAdjointPairing C D : Funᴿ(C, D) ⟶ E`, which sends `r` to `(c, d) ↦ Map_D(d, r c)`;
- `leftAdjointPairing C D : Funᴸ(D, C)ᵒᵖ ⟶ E`, which sends `l` to `(c, d) ↦ Map_C(l d, c)`.

Let `f : D ⟶ D'` be left adjoint to `g : D' ⟶ D`, and let `E'` be the subcategory for `C` and `D'`.
Composition with `g`, restriction along `id × fᵒᵖ` and composition with `f` are functors
`Funᴿ(C, D') ⟶ Funᴿ(C, D)`, `E' ⟶ E` and `Funᴸ(D', C)ᵒᵖ ⟶ Funᴸ(D, C)ᵒᵖ`
(`composeRightAdjoint`, `restrictBirepresentable`, `composeLeftAdjoint`).

## Main results

- `rightAdjointPairing_ι`, `leftAdjointPairing_ι`, `mappingSpaceFamily_eq`: the two functors on all
  simplices, in terms of the Yoneda maps of `D` and `C`.
- `leftAdjointPairing_restrictBirepresentable`: the square with `Funᴸ` commutes strictly.
- `areHomotopic_rightAdjointPairing_restrictBirepresentable`: the square with `Funᴿ` commutes up to
  homotopy in `E`.
- `IsQuasicategoryLeftAdjoint.areHomotopic_printedYonedaEmbedding`: the presheaf represented by
  `g d'` is the restriction along `fᵒᵖ` of the presheaf represented by `d'`, naturally in `d'`.
- `IsQuasicategoryLeftAdjoint.areHomotopic_toRepresentablePresheaves`: the same square with the
  full subcategories of representable presheaves.

## Differences from the book

The book draws the vertical arrows from the row of `D` to the row of `D'`. Since `g` goes from `D'`
to `D`, the functors go in the opposite direction. The book deduces the homotopy from the left
adjoint `P(f)` of the restriction functor (HTT Proposition 5.2.6.3). Here it comes directly from
the unit of the adjunction, by `AdjunctionUnitTransformation.areHomotopic_mappingSpaceDiagram`.
The book obtains `Funᴸ(D, C)ᵒᵖ ⟶ E` from the Yoneda embedding of `Cᵒᵖ`. Here it is defined directly
by `Map_C(l d, c)`. That the two functors into `E` are equivalences is not proved here. The Book's
proof of HTT Proposition 5.2.6.2, `exists_adjointFunctorEquivalence`, uses another construction, and
the two are not compared.
Since `spaces` lives in the next universe, `Funᴿ` and `Funᴸ` appear with a universe lift.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "L" => SSet.uliftFunctor

section FullSubcategory

private theorem coherentIso_vertex_cases (v : SSet.coherentIso.{u} _⦋0⦌) :
    v = SSet.coherentIso.x₀ ∨ v = SSet.coherentIso.x₁ := by
  have h := WalkingIso.equivBool.symm_apply_apply (v.obj 0)
  cases hb : WalkingIso.equivBool (v.obj 0)
  · refine Or.inl (ComposableArrows.ext₀ ?_)
    change v.obj 0 = SSet.coherentIso.x₀.obj 0
    rw [← h, hb]
    rfl
  · refine Or.inr (ComposableArrows.ext₀ ?_)
    change v.obj 0 = SSet.coherentIso.x₁.obj 0
    rw [← h, hb]
    rfl

/-- Two maps into a full subcategory are homotopic if they are homotopic in the ambient
∞-category. -/
private theorem areHomotopic_fullSubcategory_of_comp_ι {K C : SSet.{u}} [C.Quasicategory]
    {P : ObjectProperty C.HomotopyCategory} {f g : K ⟶ (fullSubcategory C P : SSet.{u})}
    (h : AreHomotopic (f ≫ (fullSubcategory C P).ι) (g ≫ (fullSubcategory C P).ι)) :
    AreHomotopic f g := by
  have : (fullSubcategory C P : SSet.{u}).Quasicategory :=
    PointwiseKanExtension.quasicategory_fullSubcategory _
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  have hH : SSet.Subcomplex.range H ≤ fullSubcategory C P := by
    refine range_le_fullSubcategory_of_vertices P H fun x ↦ ?_
    obtain ⟨k, v⟩ := x
    refine (mem_fullSubcategory_obj_zero P _).1 ?_
    obtain rfl | rfl := coherentIso_vertex_cases v
    · have hk := congrArg (fun m ↦ m.app (op ⦋0⦌) k) h₀
      exact hk ▸ (f.app (op ⦋0⦌) k).property
    · have hk := congrArg (fun m ↦ m.app (op ⦋0⦌) k) h₁
      exact hk ▸ (g.app (op ⦋0⦌) k).property
  apply (areHomotopic_iff_areLeftHomotopic f g).2
  refine ⟨coherentIsoCylinder K, Subcomplex.lift H hH, ?_, ?_⟩
  · apply (cancel_mono (fullSubcategory C P).ι).1
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Subcomplex.lift_ι H hH)).trans h₀)
  · apply (cancel_mono (fullSubcategory C P).ι).1
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Subcomplex.lift_ι H hH)).trans h₁)

end FullSubcategory

section Families

private theorem lift_const_μ (K T : SSet.{u}) (t : T _⦋0⦌) :
    lift (𝟙 _) (SSet.const (ULift.up t)) ≫ Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} K T =
      (SSet.uliftFunctor.{u + 1, u}).map (lift (𝟙 K) (SSet.const t)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨k⟩
  exact liftedProduct_apply _ _

variable {A K K' T T' : SSet.{u}}

/-- The family over `T` of diagrams `k ↦ Map_A(a (k, t), b (k, t))` of spaces. -/
def mappingSpaceFamily (a : K ⊗ T ⟶ A.op) (b : K ⊗ T ⟶ A) :
    (SSet.uliftFunctor.{u + 1, u}).obj T ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj K) spaces.{u} :=
  curry (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} K T ≫ mappingSpaceDiagram a b)

/-- The family `mappingSpaceFamily a b` on all simplices: the map `(k, t) ↦ (a (k, t), b (k, t))`
followed by the Yoneda map `Aᵒᵖ × A ⟶ spaces`. -/
theorem mappingSpaceFamily_eq (a : K ⊗ T ⟶ A.op) (b : K ⊗ T ⟶ A) :
    mappingSpaceFamily a b = curry (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} K T ≫
      (SSet.uliftFunctor.{u + 1, u}).map (lift a b) ≫ printedYonedaMap A) := by
  rw [printedYonedaMap_eq_mappingSpaceDiagram, map_mappingSpaceDiagram,
    CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd]
  rfl

theorem map_mappingSpaceFamily (t : T' ⟶ T) (a : K ⊗ T ⟶ A.op) (b : K ⊗ T ⟶ A) :
    (SSet.uliftFunctor.{u + 1, u}).map t ≫ mappingSpaceFamily a b =
      mappingSpaceFamily (K ◁ t ≫ a) (K ◁ t ≫ b) := by
  rw [mappingSpaceFamily, mappingSpaceFamily, ← map_mappingSpaceDiagram,
    ← Functor.LaxMonoidal.μ_natural_right_assoc]
  exact (curry_natural_left _ _).symm

theorem mappingSpaceFamily_pre (k : K' ⟶ K) (a : K ⊗ T ⟶ A.op) (b : K ⊗ T ⟶ A) :
    mappingSpaceFamily a b ≫ (pre ((SSet.uliftFunctor.{u + 1, u}).map k)).app spaces.{u} =
      mappingSpaceFamily (k ▷ T ≫ a) (k ▷ T ≫ b) := by
  rw [mappingSpaceFamily, mappingSpaceFamily, ← map_mappingSpaceDiagram,
    ← Functor.LaxMonoidal.μ_natural_left_assoc]
  exact curry_pre_app _ _

/-- The member of the family at a vertex of `T`. -/
theorem mappingSpaceFamily_vertex (a : K ⊗ T ⟶ A.op) (b : K ⊗ T ⟶ A) (t : T _⦋0⦌) :
    functorSimplicialSetVertexEquiv _ _
        ((mappingSpaceFamily a b).app (op ⦋0⦌) (ULift.up t)) =
      mappingSpaceDiagram (lift (𝟙 K) (SSet.const t) ≫ a) (lift (𝟙 K) (SSet.const t) ≫ b) := by
  let F := Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 1, u} K T ≫ mappingSpaceDiagram a b
  let x : ((SSet.uliftFunctor.{u + 1, u}).obj T) _⦋0⦌ := ULift.up t
  have h : functorSimplicialSetSimplexEquiv _ _ ⦋0⦌ ((curry F).app (op ⦋0⦌) x) =
      _ ◁ SSet.const x ≫ F := by
    change uncurry (SSet.yonedaEquiv.symm ((curry F).app (op ⦋0⦌) x)) = _
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.const_comp, uncurry_natural_left, uncurry_curry]
  rw [functorSimplicialSetVertexEquiv_apply]
  refine (congrArg (_ ≫ ·) h).trans ?_
  rw [← map_mappingSpaceDiagram, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
    SSet.comp_const, ← Category.assoc, ← lift_const_μ]

theorem areHomotopic_mappingSpaceFamily {B : SSet.{u}} {a : K ⊗ T ⟶ A.op} {b : K ⊗ T ⟶ A}
    {a' : K ⊗ T ⟶ B.op} {b' : K ⊗ T ⟶ B}
    (h : AreHomotopic (mappingSpaceDiagram a b) (mappingSpaceDiagram a' b')) :
    AreHomotopic (mappingSpaceFamily a b) (mappingSpaceFamily a' b') := by
  have : (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj K)
    spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  apply (areHomotopic_iff_areLeftHomotopic _ _).2
  apply (areLeftHomotopic_curry_iff _ _).2
  exact (areHomotopic_iff_areLeftHomotopic _ _).1 (h.comp_left _)

end Families

section Birepresentable

variable {C D D' : SSet.{u}}

/-- The diagram of mapping spaces for a constant second variable is the representable presheaf. -/
theorem printedYonedaPresheaf_eq_mappingSpaceDiagram {A : SSet.{u}} (x : A _⦋0⦌) :
    printedYonedaPresheaf x = mappingSpaceDiagram (𝟙 A.op) (SSet.const x) := by
  rw [printedYonedaPresheaf_eq_restriction, printedYonedaMap_eq_mappingSpaceDiagram,
    ← Category.assoc]
  refine (congrArg (· ≫ _) (lift_const_μ A.op A x)).trans ?_
  rw [map_mappingSpaceDiagram, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd]

/-- The covariant functor `Map_C(c, -)` on `C`. -/
abbrev corepresentedDiagram (c : C _⦋0⦌) : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ spaces.{u} :=
  mappingSpaceDiagram (SSet.const (SSet.opObjEquiv.symm c)) (𝟙 C)

/-- A diagram `G : C × Dᵒᵖ ⟶ spaces` is birepresentable if `G(c, -)` is a representable presheaf
on `D` for every `c`, and `G(-, d)` is corepresentable for every `d`. -/
structure IsBirepresentable
    (G : (SSet.uliftFunctor.{u + 1, u}).obj (C ⊗ D.op) ⟶ spaces.{u}) : Prop where
  representable (c : C _⦋0⦌) : ∃ d : D _⦋0⦌, AreHomotopic
    ((SSet.uliftFunctor.{u + 1, u}).map (lift (SSet.const c) (𝟙 D.op)) ≫ G)
    (printedYonedaPresheaf d)
  corepresentable (d : D.op _⦋0⦌) : ∃ c : C _⦋0⦌, AreHomotopic
    ((SSet.uliftFunctor.{u + 1, u}).map (lift (𝟙 C) (SSet.const d)) ≫ G)
    (corepresentedDiagram c)

/-- The full subcategory of `Fun(C × Dᵒᵖ, spaces)` on the birepresentable diagrams. -/
abbrev BirepresentableDiagrams (C D : SSet.{u}) :
    (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (C ⊗ D.op)) spaces.{u}).Subcomplex :=
  fullSubcategory _ fun x ↦
    IsBirepresentable (functorSimplicialSetVertexEquiv _ _ (HomotopyCategory.objEquiv x))

/-- If `r` has a left adjoint, then `(c, d) ↦ Map_D(d, r c)` is birepresentable. -/
theorem IsBirepresentable.of_right [C.Quasicategory] [D.Quasicategory] {l : D ⟶ C} {r : C ⟶ D}
    (h : IsQuasicategoryLeftAdjoint l r) :
    IsBirepresentable (mappingSpaceDiagram (snd C D.op) (fst C D.op ≫ r)) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation l r).1 h
  refine ⟨fun c ↦ ⟨r.app (op ⦋0⦌) c, ?_⟩, fun d ↦ ⟨l.app (op ⦋0⦌) (SSet.opObjEquiv d), ?_⟩⟩
  · rw [printedYonedaPresheaf_eq_mappingSpaceDiagram, map_mappingSpaceDiagram,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_fst_assoc,
      SSet.const_comp]
    exact AreHomotopic.refl _
  · rw [map_mappingSpaceDiagram, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_fst_assoc]
    have h' := (η.areHomotopic_mappingSpaceDiagram hη (SSet.const d) (𝟙 C)).symm
    rw [SSet.const_comp] at h'
    exact h'

/-- If `l` has a right adjoint, then `(c, d) ↦ Map_C(l d, c)` is birepresentable. -/
theorem IsBirepresentable.of_left [C.Quasicategory] [D.Quasicategory] {l : D ⟶ C} {r : C ⟶ D}
    (h : IsQuasicategoryLeftAdjoint l r) :
    IsBirepresentable (mappingSpaceDiagram (snd C D.op ≫ opFunctor.map l) (fst C D.op)) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation l r).1 h
  refine ⟨fun c ↦ ⟨r.app (op ⦋0⦌) c, ?_⟩, fun d ↦ ⟨l.app (op ⦋0⦌) (SSet.opObjEquiv d), ?_⟩⟩
  · rw [printedYonedaPresheaf_eq_mappingSpaceDiagram, map_mappingSpaceDiagram,
      CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_fst]
    have h' := η.areHomotopic_mappingSpaceDiagram hη (𝟙 D.op) (SSet.const c)
    rw [SSet.const_comp] at h'
    exact h'
  · rw [map_mappingSpaceDiagram, CartesianMonoidalCategory.lift_snd_assoc,
      CartesianMonoidalCategory.lift_fst, SSet.const_comp]
    exact AreHomotopic.refl _

/-- For `f ⊣ g`, restricting the presheaf represented by `d'` along `fᵒᵖ` gives the presheaf
represented by `g d'`. -/
theorem IsQuasicategoryLeftAdjoint.areHomotopic_printedYonedaPresheaf [D.Quasicategory]
    [D'.Quasicategory] {f : D ⟶ D'} {g : D' ⟶ D} (h : IsQuasicategoryLeftAdjoint f g)
    (d' : D' _⦋0⦌) :
    AreHomotopic ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f) ≫ printedYonedaPresheaf d')
      (printedYonedaPresheaf (g.app (op ⦋0⦌) d')) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  rw [printedYonedaPresheaf_eq_mappingSpaceDiagram, printedYonedaPresheaf_eq_mappingSpaceDiagram,
    map_mappingSpaceDiagram, Category.comp_id, SSet.comp_const]
  have h₂ := η.areHomotopic_mappingSpaceDiagram hη (𝟙 D.op) (SSet.const d')
  rw [Category.id_comp, SSet.const_comp] at h₂
  exact h₂

/-- Restriction along `id × fᵒᵖ` preserves birepresentable diagrams if `f` has a right adjoint. -/
theorem IsBirepresentable.precomp [D.Quasicategory] [D'.Quasicategory] {f : D ⟶ D'} {g : D' ⟶ D}
    (h : IsQuasicategoryLeftAdjoint f g)
    {G : (SSet.uliftFunctor.{u + 1, u}).obj (C ⊗ D'.op) ⟶ spaces.{u}} (hG : IsBirepresentable G) :
    IsBirepresentable ((SSet.uliftFunctor.{u + 1, u}).map (C ◁ opFunctor.map f) ≫ G) := by
  refine ⟨fun c ↦ ?_, fun d ↦ ?_⟩
  · obtain ⟨d', hd'⟩ := hG.representable c
    refine ⟨g.app (op ⦋0⦌) d', ?_⟩
    have h₁ : (SSet.uliftFunctor.{u + 1, u}).map (lift (SSet.const c) (𝟙 D.op)) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (C ◁ opFunctor.map f) ≫ G =
        (SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f) ≫
          (SSet.uliftFunctor.{u + 1, u}).map (lift (SSet.const c) (𝟙 D'.op)) ≫ G := by
      rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
      rfl
    rw [h₁]
    exact (hd'.comp_left _).trans (h.areHomotopic_printedYonedaPresheaf d')
  · obtain ⟨c, hc⟩ := hG.corepresentable ((opFunctor.map f).app (op ⦋0⦌) d)
    refine ⟨c, ?_⟩
    have h₁ : (SSet.uliftFunctor.{u + 1, u}).map (lift (𝟙 C) (SSet.const d)) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (C ◁ opFunctor.map f) ≫ G =
          (SSet.uliftFunctor.{u + 1, u}).map
            (lift (𝟙 C) (SSet.const ((opFunctor.map f).app (op ⦋0⦌) d))) ≫ G := by
      rw [← Functor.map_comp_assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.const_comp]
    rw [h₁]
    exact hc

end Birepresentable

section Comparison

open AdjointFunctorCategories (FunLeft FunRight)

variable {C D D' : SSet.{u}}

theorem mem_funRight_iff (r : (functorSimplicialSet C D) _⦋0⦌) :
    r ∈ (FunRight C D).obj (op ⦋0⦌) ↔
      ∃ l : D ⟶ C, IsQuasicategoryLeftAdjoint l (functorSimplicialSetVertexEquiv C D r) := by
  rw [FunRight, mem_fullSubcategory_obj_zero]
  rfl

theorem mem_funLeft_iff (l : (functorSimplicialSet D C) _⦋0⦌) :
    l ∈ (FunLeft D C).obj (op ⦋0⦌) ↔
      ∃ r : C ⟶ D, IsQuasicategoryLeftAdjoint (functorSimplicialSetVertexEquiv D C l) r := by
  rw [FunLeft, mem_fullSubcategory_obj_zero]
  rfl

theorem mem_birepresentableDiagrams_iff (x : (functorSimplicialSet
    ((SSet.uliftFunctor.{u + 1, u}).obj (C ⊗ D.op)) spaces.{u}) _⦋0⦌) :
    x ∈ (BirepresentableDiagrams C D).obj (op ⦋0⦌) ↔
      IsBirepresentable (functorSimplicialSetVertexEquiv _ _ x) := by
  rw [BirepresentableDiagrams, mem_fullSubcategory_obj_zero]
  rfl

/-- The universal functor `C × Funᴿ(C, D) ⟶ D`. -/
private abbrev evalRight (C D : SSet.{u}) : C ⊗ (FunRight C D : SSet.{u}) ⟶ D :=
  C ◁ (FunRight C D).ι ≫ (ihom.ev C).app D

/-- The universal functor `D × Funᴸ(D, C) ⟶ C`. -/
private abbrev evalLeft (C D : SSet.{u}) : D ⊗ (FunLeft D C : SSet.{u}) ⟶ C :=
  D ◁ (FunLeft D C).ι ≫ (ihom.ev D).app C

private theorem lift_const_ihom_ev {K X : SSet.{u}} (x : ((ihom K).obj X) _⦋0⦌) :
    lift (𝟙 K) (SSet.const x) ≫ (ihom.ev K).app X = functorSimplicialSetVertexEquiv K X x := by
  have h : functorSimplicialSetSimplexEquiv K X ⦋0⦌ x = K ◁ SSet.const x ≫ (ihom.ev K).app X :=
    (congrArg uncurry (SSet.yonedaEquiv_symm_zero x)).trans (uncurry_eq _)
  refine Eq.trans ?_ ((functorSimplicialSetVertexEquiv_apply x).trans
    (congrArg (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ ·) h)).symm
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.comp_const]

private theorem lift_const_whiskerLeft_ev {K X S : SSet.{u}} (v : S ⟶ (ihom K).obj X)
    (t : S _⦋0⦌) :
    lift (𝟙 K) (SSet.const t) ≫ K ◁ v ≫ (ihom.ev K).app X =
      functorSimplicialSetVertexEquiv K X (v.app (op ⦋0⦌) t) := by
  rw [← lift_const_ihom_ev, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
    SSet.const_comp]

private theorem lift_const_evalRight (r : (FunRight C D : SSet.{u}) _⦋0⦌) :
    lift (𝟙 C) (SSet.const r) ≫ evalRight C D = functorSimplicialSetVertexEquiv C D r.val :=
  lift_const_whiskerLeft_ev (FunRight C D).ι r

private theorem lift_const_evalLeft (l : (FunLeft D C : SSet.{u}) _⦋0⦌) :
    lift (𝟙 D) (SSet.const l) ≫ evalLeft C D = functorSimplicialSetVertexEquiv D C l.val :=
  lift_const_whiskerLeft_ev (FunLeft D C).ι l

/-- The family `(c, d) ↦ Map_D(d, r c)`, for `r` in `Funᴿ(C, D)`. -/
private def rightFamily (C D : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (FunRight C D : SSet.{u}) ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (C ⊗ D.op)) spaces.{u} :=
  mappingSpaceFamily (fst (C ⊗ D.op) _ ≫ snd C D.op) (fst C D.op ▷ _ ≫ evalRight C D)

/-- The family `(c, d) ↦ Map_C(l d, c)`, for `l` in `Funᴸ(D, C)ᵒᵖ`. -/
private def leftFamily (C D : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (FunLeft D C : SSet.{u}).op ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (C ⊗ D.op)) spaces.{u} :=
  mappingSpaceFamily (snd C D.op ▷ _ ≫ opFunctor.map (evalLeft C D))
    (fst (C ⊗ D.op) _ ≫ fst C D.op)

private theorem rightFamily_vertex (r : (FunRight C D : SSet.{u}) _⦋0⦌) :
    functorSimplicialSetVertexEquiv _ _ ((rightFamily C D).app (op ⦋0⦌) (ULift.up r)) =
      mappingSpaceDiagram (snd C D.op)
        (fst C D.op ≫ functorSimplicialSetVertexEquiv C D r.val) := by
  refine (mappingSpaceFamily_vertex _ _ r).trans (congrArg₂ mappingSpaceDiagram ?_ ?_)
  · rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · rw [← lift_const_evalRight, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
      ← Category.assoc, CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.id_comp,
      Category.comp_id]

private theorem leftFamily_vertex (l : (FunLeft D C : SSet.{u}).op _⦋0⦌) :
    functorSimplicialSetVertexEquiv _ _ ((leftFamily C D).app (op ⦋0⦌) (ULift.up l)) =
      mappingSpaceDiagram (snd C D.op ≫ opFunctor.map
        (functorSimplicialSetVertexEquiv D C (SSet.opObjEquiv l).val)) (fst C D.op) := by
  refine (mappingSpaceFamily_vertex _ _ l).trans (congrArg₂ mappingSpaceDiagram ?_ ?_)
  · rw [← lift_const_evalLeft, Functor.map_comp, ← Category.assoc]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ opFunctor.map (evalLeft C D)) ?_)
    rfl
  · rw [CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-- The functor `Funᴿ(C, D) ⟶ E` of HTT Remark 5.2.6.4, `r ↦ ((c, d) ↦ Map_D(d, r c))`. -/
def rightAdjointPairing (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    (SSet.uliftFunctor.{u + 1, u}).obj (FunRight C D : SSet.{u}) ⟶
      (BirepresentableDiagrams C D : SSet.{u + 1}) :=
  Subcomplex.lift (rightFamily C D) (range_le_fullSubcategory_of_vertices _ _ fun r ↦ by
    obtain ⟨l, hl⟩ := (mem_funRight_iff _).1 r.down.property
    exact (rightFamily_vertex r.down).symm ▸ IsBirepresentable.of_right hl)

/-- The functor `Funᴸ(D, C)ᵒᵖ ⟶ E` of HTT Remark 5.2.6.4, `l ↦ ((c, d) ↦ Map_C(l d, c))`. -/
def leftAdjointPairing (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    (SSet.uliftFunctor.{u + 1, u}).obj (FunLeft D C : SSet.{u}).op ⟶
      (BirepresentableDiagrams C D : SSet.{u + 1}) :=
  Subcomplex.lift (leftFamily C D) (range_le_fullSubcategory_of_vertices _ _ fun l ↦ by
    obtain ⟨r, hr⟩ := (mem_funLeft_iff _).1 (SSet.opObjEquiv l.down).property
    exact (leftFamily_vertex l.down).symm ▸ IsBirepresentable.of_left hr)

/-- `rightAdjointPairing` on all simplices: it is the family `(c, d, r) ↦ Map_D(d, r c)`. With
`mappingSpaceFamily_eq` this expresses it by the Yoneda map of `D`. -/
theorem rightAdjointPairing_ι (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    rightAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι =
      mappingSpaceFamily (fst (C ⊗ D.op) (FunRight C D : SSet.{u}) ≫ snd C D.op)
        (fst C D.op ▷ (FunRight C D : SSet.{u}) ≫ C ◁ (FunRight C D).ι ≫ (ihom.ev C).app D) :=
  Subcomplex.lift_ι _ _

/-- `leftAdjointPairing` on all simplices: it is the family `(c, d, l) ↦ Map_C(l d, c)`. With
`mappingSpaceFamily_eq` this expresses it by the Yoneda map of `C`. -/
theorem leftAdjointPairing_ι (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] :
    leftAdjointPairing C D ≫ (BirepresentableDiagrams C D).ι =
      mappingSpaceFamily (A := C)
        (snd C D.op ▷ (FunLeft D C : SSet.{u}).op ≫
          opFunctor.map (D ◁ (FunLeft D C).ι ≫ (ihom.ev D).app C))
        (fst (C ⊗ D.op) (FunLeft D C : SSet.{u}).op ≫ fst C D.op) :=
  Subcomplex.lift_ι _ _

/-- On vertices, `rightAdjointPairing` sends `r` to the diagram `Map_D(d, r c)`. -/
theorem rightAdjointPairing_vertex [C.Quasicategory] [D.Quasicategory]
    (r : (FunRight C D : SSet.{u}) _⦋0⦌) :
    functorSimplicialSetVertexEquiv _ _
        ((rightAdjointPairing C D).app (op ⦋0⦌) (ULift.up r)).val =
      mappingSpaceDiagram (snd C D.op) (fst C D.op ≫ functorSimplicialSetVertexEquiv C D r.val) :=
  rightFamily_vertex r

/-- On vertices, `leftAdjointPairing` sends `l` to the diagram `Map_C(l d, c)`. -/
theorem leftAdjointPairing_vertex [C.Quasicategory] [D.Quasicategory]
    (l : (FunLeft D C : SSet.{u}).op _⦋0⦌) :
    functorSimplicialSetVertexEquiv _ _
        ((leftAdjointPairing C D).app (op ⦋0⦌) (ULift.up l)).val =
      mappingSpaceDiagram (snd C D.op ≫ opFunctor.map
        (functorSimplicialSetVertexEquiv D C (SSet.opObjEquiv l).val)) (fst C D.op) :=
  leftFamily_vertex l

private theorem functorSimplicialSetVertexEquiv_map {K X Y : SSet.{u}} (g : X ⟶ Y)
    (x : ((ihom K).obj X) _⦋0⦌) :
    functorSimplicialSetVertexEquiv K Y (((ihom K).map g).app (op ⦋0⦌) x) =
      functorSimplicialSetVertexEquiv K X x ≫ g := by
  rw [← lift_const_whiskerLeft_ev, ← lift_const_ihom_ev, Category.assoc]
  exact congrArg (_ ≫ ·) (ihom.ev_naturality K g)

private theorem functorSimplicialSetVertexEquiv_pre {K K' X : SSet.{u}} (f : K' ⟶ K)
    (x : ((ihom K).obj X) _⦋0⦌) :
    functorSimplicialSetVertexEquiv K' X (((pre f).app X).app (op ⦋0⦌) x) =
      f ≫ functorSimplicialSetVertexEquiv K X x := by
  rw [← lift_const_whiskerLeft_ev, ← lift_const_ihom_ev, id_tensor_pre_app_comp_ev,
    ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, ← Category.assoc,
    CartesianMonoidalCategory.comp_lift, SSet.comp_const, Category.id_comp, Category.comp_id]

variable {f : D ⟶ D'} {g : D' ⟶ D} (h : IsQuasicategoryLeftAdjoint f g)

/-- Composition with the right adjoint `g`, as a functor `Funᴿ(C, D') ⟶ Funᴿ(C, D)`. -/
def composeRightAdjoint (C : SSet.{u}) :
    (FunRight C D' : SSet.{u}) ⟶ (FunRight C D : SSet.{u}) :=
  Subcomplex.lift ((FunRight C D').ι ≫ (ihom C).map g)
    (range_le_fullSubcategory_of_vertices _ _ fun r ↦ by
      obtain ⟨l, hl⟩ := (mem_funRight_iff _).1 r.property
      refine ⟨f ≫ l, ?_⟩
      exact (functorSimplicialSetVertexEquiv_map g r.val).symm ▸
        isQuasicategoryLeftAdjoint_comp f l g _ h hl)

@[reassoc]
theorem composeRightAdjoint_ι (C : SSet.{u}) :
    composeRightAdjoint h C ≫ (FunRight C D).ι = (FunRight C D').ι ≫ (ihom C).map g :=
  Subcomplex.lift_ι _ _

/-- Composition with the left adjoint `f`, as a functor `Funᴸ(D', C) ⟶ Funᴸ(D, C)`. -/
def composeLeftAdjoint (C : SSet.{u}) :
    (FunLeft D' C : SSet.{u}) ⟶ (FunLeft D C : SSet.{u}) :=
  Subcomplex.lift ((FunLeft D' C).ι ≫ (pre f).app C)
    (range_le_fullSubcategory_of_vertices _ _ fun l ↦ by
      obtain ⟨r, hr⟩ := (mem_funLeft_iff _).1 l.property
      refine ⟨r ≫ g, ?_⟩
      exact (functorSimplicialSetVertexEquiv_pre f l.val).symm ▸
        isQuasicategoryLeftAdjoint_comp f _ g r h hr)

@[reassoc]
theorem composeLeftAdjoint_ι (C : SSet.{u}) :
    composeLeftAdjoint h C ≫ (FunLeft D C).ι = (FunLeft D' C).ι ≫ (pre f).app C :=
  Subcomplex.lift_ι _ _

/-- Restriction along `id × fᵒᵖ`, as a functor `E' ⟶ E`. -/
def restrictBirepresentable [D.Quasicategory] [D'.Quasicategory] (C : SSet.{u}) :
    (BirepresentableDiagrams C D' : SSet.{u + 1}) ⟶ (BirepresentableDiagrams C D : SSet.{u + 1}) :=
  Subcomplex.lift ((BirepresentableDiagrams C D').ι ≫
      (pre ((SSet.uliftFunctor.{u + 1, u}).map (C ◁ opFunctor.map f))).app spaces.{u})
    (range_le_fullSubcategory_of_vertices _ _ fun G ↦ by
      have hG := (mem_birepresentableDiagrams_iff _).1 G.property
      change IsBirepresentable (functorSimplicialSetVertexEquiv _ _ _)
      exact (functorSimplicialSetVertexEquiv_pre _ G.val).symm ▸ hG.precomp h)

@[reassoc]
theorem restrictBirepresentable_ι [D.Quasicategory] [D'.Quasicategory] (C : SSet.{u}) :
    restrictBirepresentable h C ≫ (BirepresentableDiagrams C D).ι =
      (BirepresentableDiagrams C D').ι ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map (C ◁ opFunctor.map f))).app spaces.{u} :=
  Subcomplex.lift_ι _ _

private theorem comp_restrictBirepresentable_ι [D.Quasicategory] [D'.Quasicategory]
    {S : SSet.{u + 1}} (m : S ⟶ (BirepresentableDiagrams C D' : SSet.{u + 1})) :
    (m ≫ restrictBirepresentable h C) ≫ (BirepresentableDiagrams C D).ι =
      (m ≫ (BirepresentableDiagrams C D').ι) ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map (C ◁ opFunctor.map f))).app spaces.{u} :=
  (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (restrictBirepresentable_ι h C)).trans
    (Category.assoc _ _ _).symm)

private theorem ev_pre_factor {K K' S S' X : SSet.{u}} (f : K ⟶ K') (i : S ⟶ (ihom K').obj X)
    (j : S ⟶ S') (i' : S' ⟶ (ihom K).obj X) (w : j ≫ i' = i ≫ (pre f).app X) :
    f ▷ S ≫ K' ◁ i ≫ (ihom.ev K').app X = K ◁ j ≫ K ◁ i' ≫ (ihom.ev K).app X := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, w, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, id_tensor_pre_app_comp_ev, whisker_exchange_assoc]

private theorem ev_map_factor {K S S' X Y : SSet.{u}} (g : X ⟶ Y) (i : S ⟶ (ihom K).obj X)
    (j : S ⟶ S') (i' : S' ⟶ (ihom K).obj Y) (w : j ≫ i' = i ≫ (ihom K).map g) :
    K ◁ j ≫ K ◁ i' ≫ (ihom.ev K).app Y = (K ◁ i ≫ (ihom.ev K).app X) ≫ g := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, w, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (ihom.ev_naturality K g)

/-- HTT Remark 5.2.6.4, the right square: for `f ⊣ g`, restriction along `id × fᵒᵖ` corresponds
strictly to composition with `f` on `Funᴸ(D', C)ᵒᵖ`. -/
theorem leftAdjointPairing_restrictBirepresentable [C.Quasicategory] [D.Quasicategory]
    [D'.Quasicategory] :
    leftAdjointPairing C D' ≫ restrictBirepresentable h C =
      (SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (composeLeftAdjoint h C)) ≫
        leftAdjointPairing C D := by
  have hev : f ▷ _ ≫ evalLeft C D' = D ◁ composeLeftAdjoint h C ≫ evalLeft C D :=
    ev_pre_factor f _ _ _ (composeLeftAdjoint_ι h C)
  apply (cancel_mono (BirepresentableDiagrams C D).ι).1
  rw [comp_restrictBirepresentable_ι, Category.assoc, leftAdjointPairing, leftAdjointPairing,
    Subcomplex.lift_ι, Subcomplex.lift_ι]
  refine (mappingSpaceFamily_pre _ _ _).trans
    (Eq.trans (congrArg₂ mappingSpaceFamily ?_ ?_) (map_mappingSpaceFamily _ _ _).symm)
  · exact congrArg (fun m : D.op ⊗ (FunLeft D' C : SSet.{u}).op ⟶ C.op ↦ snd C D.op ▷ _ ≫ m)
      (congrArg opFunctor.map hev)
  · rfl

/-- HTT Remark 5.2.6.4, the left square: for `f ⊣ g`, restriction along `id × fᵒᵖ` corresponds, up
to homotopy, to composition with `g` on `Funᴿ(C, D')`. -/
theorem areHomotopic_rightAdjointPairing_restrictBirepresentable [C.Quasicategory]
    [D.Quasicategory] [D'.Quasicategory] :
    AreHomotopic (rightAdjointPairing C D' ≫ restrictBirepresentable h C)
      ((SSet.uliftFunctor.{u + 1, u}).map (composeRightAdjoint h C) ≫
        rightAdjointPairing C D) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  have hev : C ◁ composeRightAdjoint h C ≫ evalRight C D = evalRight C D' ≫ g :=
    ev_map_factor g _ _ _ (composeRightAdjoint_ι h C)
  have : (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (C ⊗ D.op))
    spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  apply areHomotopic_fullSubcategory_of_comp_ι
  rw [comp_restrictBirepresentable_ι, Category.assoc, rightAdjointPairing, rightAdjointPairing,
    Subcomplex.lift_ι, Subcomplex.lift_ι]
  refine Eq.mpr (congrArg₂ AreHomotopic (mappingSpaceFamily_pre _ _ _)
    (map_mappingSpaceFamily _ _ _)) ?_
  have h' := areHomotopic_mappingSpaceFamily (η.areHomotopic_mappingSpaceDiagram hη
    (fst (C ⊗ D.op) (FunRight C D' : SSet.{u}) ≫ snd C D.op)
    (fst C D.op ▷ _ ≫ evalRight C D'))
  refine Eq.mp (congrArg₂ AreHomotopic (congrArg₂ mappingSpaceFamily ?_ ?_)
    (congrArg₂ mappingSpaceFamily ?_ ?_)) h'
  · rfl
  · rfl
  · rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (fst C D.op ▷ _ ≫ ·) hev.symm).trans ?_)
    rfl

end Comparison

section Yoneda

variable {D D' : SSet.{u}} {f : D ⟶ D'} {g : D' ⟶ D}

theorem printedYonedaEmbedding_eq_mappingSpaceFamily (A : SSet.{u}) :
    printedYonedaEmbedding A = mappingSpaceFamily (fst A.op A) (snd A.op A) := by
  rw [printedYonedaEmbedding, mappingSpaceFamily, printedYonedaMap_eq_mappingSpaceDiagram]

/-- The square of Yoneda embeddings in HTT Remark 5.2.6.4: for `f ⊣ g`, the presheaf represented by
`g d'` is, naturally in `d'`, the restriction along `fᵒᵖ` of the presheaf represented by `d'`. -/
theorem IsQuasicategoryLeftAdjoint.areHomotopic_printedYonedaEmbedding [D.Quasicategory]
    [D'.Quasicategory] (h : IsQuasicategoryLeftAdjoint f g) :
    AreHomotopic
      (printedYonedaEmbedding D' ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})
      ((SSet.uliftFunctor.{u + 1, u}).map g ≫ printedYonedaEmbedding D) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  rw [printedYonedaEmbedding_eq_mappingSpaceFamily, printedYonedaEmbedding_eq_mappingSpaceFamily]
  refine Eq.mpr (congrArg₂ AreHomotopic (mappingSpaceFamily_pre _ _ _)
    (map_mappingSpaceFamily _ _ _)) ?_
  exact areHomotopic_mappingSpaceFamily
    (η.areHomotopic_mappingSpaceDiagram hη (fst D.op D') (snd D.op D'))

/-- The full subcategory `P⁰(D)` of `P(D)` on the essential image of the Yoneda embedding. -/
abbrev RepresentablePresheaves (D : SSet.{u}) :
    (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj D.op) spaces.{u}).Subcomplex :=
  essentialImageSubcategory (printedYonedaEmbedding D)

private theorem vertexEquiv_symm_printedYonedaPresheaf {A : SSet.{u}} (x : A _⦋0⦌) :
    (functorSimplicialSetVertexEquiv _ _).symm (printedYonedaPresheaf x) =
      (printedYonedaEmbedding A).app (op ⦋0⦌) (ULift.up x) := by
  rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact (printedYonedaPresheaf_asVertex x).symm

private theorem pre_printedYonedaEmbedding_app (f : D ⟶ D') (d' : D' _⦋0⦌) :
    ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u}).app (op ⦋0⦌)
        ((printedYonedaEmbedding D').app (op ⦋0⦌) (ULift.up d')) =
      (functorSimplicialSetVertexEquiv _ _).symm
        ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f) ≫ printedYonedaPresheaf d') := by
  apply (Equiv.eq_symm_apply _).2
  refine (functorSimplicialSetVertexEquiv_pre _ _).trans ?_
  exact congrArg (_ ≫ ·)
    ((Equiv.symm_apply_eq _).1 (vertexEquiv_symm_printedYonedaPresheaf d')).symm

private theorem nonempty_iso_pre_printedYonedaEmbedding [D.Quasicategory] [D'.Quasicategory]
    (h : IsQuasicategoryLeftAdjoint f g) (d' : D' _⦋0⦌) :
    Nonempty (HomotopyCategory.mk ((printedYonedaEmbedding D).app (op ⦋0⦌)
        (ULift.up (g.app (op ⦋0⦌) d'))) ≅
      HomotopyCategory.mk (((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app
        spaces.{u}).app (op ⦋0⦌) ((printedYonedaEmbedding D').app (op ⦋0⦌) (ULift.up d')))) := by
  rw [pre_printedYonedaEmbedding_app, ← vertexEquiv_symm_printedYonedaPresheaf]
  exact (h.areHomotopic_printedYonedaPresheaf d').symm

private theorem essentialImageProperty_app {A X Y : SSet.{u}} {j : A ⟶ X} {j' : D ⟶ Y}
    (ρ : X ⟶ Y) (φ : A _⦋0⦌ → D _⦋0⦌)
    (h : ∀ a, Nonempty (HomotopyCategory.mk (j'.app (op ⦋0⦌) (φ a)) ≅
      HomotopyCategory.mk (ρ.app (op ⦋0⦌) (j.app (op ⦋0⦌) a))))
    (G : X _⦋0⦌) (hG : essentialImageProperty j (HomotopyCategory.mk G)) :
    essentialImageProperty j' (HomotopyCategory.mk (ρ.app (op ⦋0⦌) G)) := by
  obtain ⟨x, ⟨e⟩⟩ := hG
  obtain ⟨a, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨e'⟩ := h a
  exact ⟨HomotopyCategory.mk (φ a), ⟨e' ≪≫ (mapHomotopyCategory ρ).mapIso e⟩⟩

/-- For `f ⊣ g`, restriction along `fᵒᵖ` carries `P⁰(D')` into `P⁰(D)`. -/
def restrictRepresentable [D.Quasicategory] [D'.Quasicategory]
    (h : IsQuasicategoryLeftAdjoint f g) :
    (RepresentablePresheaves D' : SSet.{u + 1}) ⟶ (RepresentablePresheaves D : SSet.{u + 1}) :=
  Subcomplex.lift ((RepresentablePresheaves D').ι ≫
      (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})
    (range_le_fullSubcategory_of_vertices _ _ fun G ↦
      essentialImageProperty_app (j := printedYonedaEmbedding D') (j' := printedYonedaEmbedding D)
        ((pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u})
        (fun d' ↦ ULift.up (g.app (op ⦋0⦌) d'.down))
        (fun d' ↦ nonempty_iso_pre_printedYonedaEmbedding h d'.down) G.val
          ((mem_fullSubcategory_obj_zero _ _).1 G.property))

@[reassoc]
theorem restrictRepresentable_ι [D.Quasicategory] [D'.Quasicategory]
    (h : IsQuasicategoryLeftAdjoint f g) :
    restrictRepresentable h ≫ (RepresentablePresheaves D).ι =
      (RepresentablePresheaves D').ι ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u} :=
  Subcomplex.lift_ι _ _

/-- The square of HTT Remark 5.2.6.4 on representable presheaves: for `f ⊣ g`, the functor
`P⁰(D') ⟶ P⁰(D)` given by restriction along `fᵒᵖ` corresponds to `g` up to homotopy. -/
theorem IsQuasicategoryLeftAdjoint.areHomotopic_toRepresentablePresheaves [D.Quasicategory]
    [D'.Quasicategory] (h : IsQuasicategoryLeftAdjoint f g) :
    AreHomotopic (toEssentialImage (printedYonedaEmbedding D') ≫ restrictRepresentable h)
      ((SSet.uliftFunctor.{u + 1, u}).map g ≫ toEssentialImage (printedYonedaEmbedding D)) := by
  have : (functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj D.op)
    spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  apply areHomotopic_fullSubcategory_of_comp_ι
  refine Eq.mpr (congrArg₂ AreHomotopic ?_ ?_) h.areHomotopic_printedYonedaEmbedding
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restrictRepresentable_ι h)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (toEssentialImage_ι _))
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (toEssentialImage_ι _))

end Yoneda

end

end HigherToposTheory
