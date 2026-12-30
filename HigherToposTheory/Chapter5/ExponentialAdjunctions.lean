module

public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
public import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
public import HigherToposTheory.Chapter3.CartesianExponentials
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty

/-!
# Adjunctions on functor categories

Let `f : C ⟶ D` be a functor of ∞-categories with right adjoint `g`, and let `η` be a unit of the
adjunction. For every simplicial set `K`, composition with `η` is a natural transformation `ηᴷ` from
the identity of `Fun(K, C)` to the composite of `Fun(K, f)` and `Fun(K, g)`
(`AdjunctionUnitTransformation.postcompose`). We show that `ηᴷ` is the unit of an adjunction between
the homotopy categories of `Fun(K, C)` and `Fun(K, D)`
(`AdjunctionUnitTransformation.exists_adjunction_postcompose`). For `K = Δ¹` this describes the
transpose of a square, including its homotopy.

For the proof, let `ε` be a counit of the adjunction, obtained from the opposite adjunction. It need
not be compatible with `η`, but the two triangle composites
```
  g ⟶ g f g ⟶ g,    f ⟶ f g f ⟶ f
```
are equivalences at every object. Hence so are the corresponding composites for `Fun(K, C)` and
`Fun(K, D)`, because equivalences in functor categories are detected at the vertices of `K`. This
suffices for the bijection between morphisms.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom quasicategory_op
  simplicialHomotopyOfCylinder)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe u v₁ v₂ u₁ u₂

namespace HigherToposTheory

noncomputable section

/-! ### Ordinary categories -/

section Ordinary

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {F : A ⥤ B} {G : B ⥤ A}

private theorem exists_adjunction_of_bijective (η : 𝟭 A ⟶ F ⋙ G)
    (h : ∀ a b, Function.Bijective fun φ : F.obj a ⟶ b ↦ η.app a ≫ G.map φ) :
    ∃ adj : F ⊣ G, adj.unit = η := by
  let E (a : A) (b : B) : (F.obj a ⟶ b) ≃ (a ⟶ G.obj b) := Equiv.ofBijective _ (h a b)
  have hn {a a' : A} (k : a' ⟶ a) : k ≫ η.app a = η.app a' ≫ G.map (F.map k) := η.naturality k
  let adj : F ⊣ G := Adjunction.mkOfHomEquiv
    { homEquiv := E
      homEquiv_naturality_left_symm := by
        intro a' a b k φ
        apply (E a' b).injective
        rw [Equiv.apply_symm_apply]
        change k ≫ φ = η.app a' ≫ G.map (F.map k ≫ (E a b).symm φ)
        have hφ : η.app a ≫ G.map ((E a b).symm φ) = φ := (E a b).apply_symm_apply φ
        rw [G.map_comp, ← Category.assoc, ← hn, Category.assoc, hφ]
      homEquiv_naturality_right := by
        intro a b b' φ k
        change η.app a ≫ G.map (φ ≫ k) = (η.app a ≫ G.map φ) ≫ G.map k
        rw [G.map_comp, Category.assoc] }
  refine ⟨adj, ?_⟩
  ext a
  change η.app a ≫ G.map (𝟙 _) = _
  rw [G.map_id]
  exact Category.comp_id _

/-- A natural transformation `η` is a unit as soon as there is a transformation `ε` such that the
two triangle composites are isomorphisms. -/
private theorem exists_adjunction_of_isIso_triangles (η : 𝟭 A ⟶ F ⋙ G) (ε : G ⋙ F ⟶ 𝟭 B)
    (h₁ : ∀ a, IsIso (F.map (η.app a) ≫ ε.app (F.obj a)))
    (h₂ : ∀ b, IsIso (η.app (G.obj b) ≫ G.map (ε.app b))) :
    ∃ adj : F ⊣ G, adj.unit = η := by
  refine exists_adjunction_of_bijective η fun a b ↦ ⟨fun φ φ' h ↦ ?_, fun ψ ↦ ?_⟩
  · have hε (χ : F.obj a ⟶ b) : F.map (G.map χ) ≫ ε.app b = ε.app (F.obj a) ≫ χ := ε.naturality χ
    have key (χ : F.obj a ⟶ b) : F.map (η.app a ≫ G.map χ) ≫ ε.app b =
        (F.map (η.app a) ≫ ε.app (F.obj a)) ≫ χ := by
      rw [F.map_comp, Category.assoc, hε, Category.assoc]
    have := h₁ a
    have h' : F.map (η.app a ≫ G.map φ) ≫ ε.app b = F.map (η.app a ≫ G.map φ') ≫ ε.app b :=
      congrArg (fun χ ↦ F.map χ ≫ ε.app b) h
    rw [key, key] at h'
    exact (cancel_epi _).1 h'
  · have := h₂ b
    let t := inv (η.app (G.obj b) ≫ G.map (ε.app b))
    refine ⟨F.map (ψ ≫ t) ≫ ε.app b, ?_⟩
    have hn : (ψ ≫ t) ≫ η.app (G.obj b) = η.app a ≫ G.map (F.map (ψ ≫ t)) := η.naturality _
    change η.app a ≫ G.map (F.map (ψ ≫ t) ≫ ε.app b) = ψ
    rw [G.map_comp, ← Category.assoc, ← hn, Category.assoc, Category.assoc]
    exact (congrArg (ψ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)

/-- If transposition along `η` and transposition along `ε` are both bijective, then the two triangle
composites of `η` and `ε` are isomorphisms. -/
private theorem isIso_triangles_of_bijective (η : 𝟭 A ⟶ F ⋙ G) (ε : G ⋙ F ⟶ 𝟭 B)
    (hη : ∀ a b, Function.Bijective fun φ : F.obj a ⟶ b ↦ η.app a ≫ G.map φ)
    (hε : ∀ a b, Function.Bijective fun ψ : a ⟶ G.obj b ↦ F.map ψ ≫ ε.app b) :
    (∀ a, IsIso (F.map (η.app a) ≫ ε.app (F.obj a))) ∧
      ∀ b, IsIso (η.app (G.obj b) ≫ G.map (ε.app b)) := by
  constructor
  · intro a
    let s : F.obj a ⟶ F.obj a := F.map (η.app a) ≫ ε.app (F.obj a)
    have hs (b : B) : Function.Bijective fun φ : F.obj a ⟶ b ↦ s ≫ φ := by
      refine Eq.subst (motive := Function.Bijective) (funext fun φ ↦ ?_) ((hε a b).comp (hη a b))
      symm
      have hn : F.map (G.map φ) ≫ ε.app b = ε.app (F.obj a) ≫ φ := ε.naturality φ
      change (F.map (η.app a) ≫ ε.app (F.obj a)) ≫ φ = F.map (η.app a ≫ G.map φ) ≫ ε.app b
      rw [F.map_comp, Category.assoc, Category.assoc, hn]
    obtain ⟨r, hr⟩ := (hs _).2 (𝟙 _)
    refine ⟨r, hr, (hs _).1 ?_⟩
    change s ≫ r ≫ s = s ≫ 𝟙 _
    rw [← Category.assoc, show s ≫ r = 𝟙 _ from hr, Category.id_comp, Category.comp_id]
  · intro b
    let s : G.obj b ⟶ G.obj b := η.app (G.obj b) ≫ G.map (ε.app b)
    have hs (a : A) : Function.Bijective fun ψ : a ⟶ G.obj b ↦ ψ ≫ s := by
      refine Eq.subst (motive := Function.Bijective) (funext fun ψ ↦ ?_) ((hη a b).comp (hε a b))
      symm
      have hn : ψ ≫ η.app (G.obj b) = η.app a ≫ G.map (F.map ψ) := η.naturality ψ
      change ψ ≫ η.app (G.obj b) ≫ G.map (ε.app b) = η.app a ≫ G.map (F.map ψ ≫ ε.app b)
      rw [G.map_comp, ← Category.assoc, hn, Category.assoc]
    obtain ⟨r, hr⟩ := (hs _).2 (𝟙 _)
    refine ⟨r, (hs _).1 ?_, hr⟩
    change (s ≫ r) ≫ s = 𝟙 _ ≫ s
    rw [Category.assoc, show r ≫ s = 𝟙 _ from hr, Category.id_comp, Category.comp_id]

end Ordinary

/-! ### The counit -/

variable {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}

private theorem homMk_comp_eq_iff_op {X : SSet.{u}} [X.Quasicategory] {x y z : X _⦋0⦌}
    {a : Edge x y} {b : Edge y z} {c : Edge x z} :
    homMk a ≫ homMk b = homMk c ↔ homMk (opEdge b) ≫ homMk (opEdge a) = homMk (opEdge c) := by
  let : X.op.Quasicategory := quasicategory_op
  constructor
  · intro h
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq h
    exact homMk_comp_homMk (opTriangle t)
  · intro h
    obtain ⟨t⟩ := compStruct_of_homMk_comp_eq h
    exact homMk_comp_homMk (unopTriangle t)

private theorem homMk_eq_iff_op {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    {a b : Edge x y} : homMk a = homMk b ↔ homMk (opEdge a) = homMk (opEdge b) := by
  have h := homMk_comp_eq_iff_op (a := a) (b := Edge.id y) (c := b)
  rwa [opEdge_id, HomotopyCategory.homMk_id, HomotopyCategory.homMk_id, Category.comp_id,
    Category.id_comp] at h

/-- The edge underlying an edge of the opposite. -/
private theorem exists_opEdge_eq {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : X.op.Edge (opObjEquiv.symm y) (opObjEquiv.symm x)) : ∃ e' : Edge x y, opEdge e' = e :=
  ⟨Edge.mk (opObjEquiv e.edge) (by simp [SSet.δ_opObjEquiv, e.tgt_eq])
    (by simp [SSet.δ_opObjEquiv, e.src_eq]), Edge.ext (Equiv.symm_apply_apply _ _)⟩

variable [C.Quasicategory] [D.Quasicategory]

omit [C.Quasicategory] [D.Quasicategory] in
/-- The components of the counit are the components of the opposite unit. -/
private theorem opEdge_opCounit
    (η : AdjunctionUnitTransformation (opFunctor.map g) (opFunctor.map f)) (d : D _⦋0⦌) :
    opEdge (Edge.ofSimplicialObjectHomotopy η.opCounit.toSimplicialObjectHomotopy d) =
      η.component (opObjEquiv.symm d) := by
  apply Edge.ext
  have h₁ := congrArg SSet.yonedaEquiv (η.component_yoneda (opObjEquiv.symm d))
  have h₂ := congrArg SSet.yonedaEquiv (simplicialHomotopy_component_yoneda η.opCounit d)
  rw [Equiv.apply_symm_apply] at h₁ h₂
  refine ((opEdge_edge _).trans (congrArg opObjEquiv.symm h₂)).trans (Eq.trans ?_ h₁.symm)
  let s : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let c := (SSet.const (opObjEquiv.symm d) : (Δ[1] : SSet.{u}) ⟶ D.op).app (op ⦋1⦌) s
  change opObjEquiv.symm (opObjEquiv (η.h.app (op ⦋1⦌)
      (c, opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) s)))) =
    η.h.app (op ⦋1⦌) (c, s)
  rw [Equiv.symm_apply_apply]
  apply congrArg (fun t : (Δ[1] : SSet.{u}) _⦋1⦌ ↦ η.h.app (op ⦋1⦌) (c, t))
  apply stdSimplex.ext
  intro j
  rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  exact Fin.rev_rev j

/-- An adjunction has a counit: a transformation `ε` such that `ψ ↦ f(ψ) ≫ ε` is a bijection from
the morphisms `c ⟶ g(d)` to the morphisms `f(c) ⟶ d` in the homotopy categories. -/
private theorem exists_counit (h : IsQuasicategoryLeftAdjoint f g) :
    ∃ ε : SSet.Homotopy (g ≫ f) (𝟙 D), ∀ (c : C _⦋0⦌) (d : D _⦋0⦌),
      Function.Bijective fun ψ : HomotopyCategory.mk c ⟶ HomotopyCategory.mk (g.app (op ⦋0⦌) d) ↦
        (mapHomotopyCategory f).map ψ ≫
          homMk (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy d) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 h.op
  refine ⟨η.opCounit, fun c d ↦ ?_⟩
  have key := bijective_ordinaryUnit η hη (HomotopyCategory.mk (opObjEquiv.symm d))
    (HomotopyCategory.mk (opObjEquiv.symm c))
  let e : Edge (f.app (op ⦋0⦌) (g.app (op ⦋0⦌) d)) d :=
    Edge.ofSimplicialObjectHomotopy η.opCounit.toSimplicialObjectHomotopy d
  have he : opEdge e = η.component (opObjEquiv.symm d) := opEdge_opCounit η d
  -- Transposition in the opposite ∞-categories.
  have hop (a : Edge c (g.app (op ⦋0⦌) d)) (k : Edge (f.app (op ⦋0⦌) c) d) :
      homMk (a.map f) ≫ homMk e = homMk k ↔
        (ordinaryUnit η).app (HomotopyCategory.mk (opObjEquiv.symm d)) ≫
          (mapHomotopyCategory (opFunctor.map f)).map (homMk (opEdge a)) = homMk (opEdge k) := by
    rw [homMk_comp_eq_iff_op, he]
    rfl
  constructor
  · intro ψ ψ' hψ
    obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom ψ
    obtain ⟨b, rfl⟩ := exists_edge_of_homotopyCategory_hom ψ'
    obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom (homMk (a.map f) ≫ homMk e)
    refine homMk_eq_iff_op.2 (key.1 ?_)
    exact ((hop a k).1 hk.symm).trans ((hop b k).1 (hψ.symm.trans hk.symm)).symm
  · intro φ
    obtain ⟨k, rfl⟩ := exists_edge_of_homotopyCategory_hom φ
    obtain ⟨χ, hχ⟩ := key.2 (homMk (opEdge k))
    obtain ⟨x, rfl⟩ := exists_edge_of_homotopyCategory_hom χ
    obtain ⟨a, rfl⟩ := exists_opEdge_eq x
    exact ⟨homMk a, (hop a k).2 hχ⟩

/-! ### Functor categories -/

/-- Composition with a natural transformation `η` from the identity of `C` to `f ≫ g`, as a
transformation of endofunctors of `Fun(K, C)`. -/
def AdjunctionUnitTransformation.postcompose (η : AdjunctionUnitTransformation f g) (K : SSet.{u}) :
    AdjunctionUnitTransformation ((ihom K).map f) ((ihom K).map g) :=
  simplicialHomotopyOfCylinder (simplicialHomotopyPostcompose K η).h
    ((simplicialHomotopyPostcompose K η).h₀.trans ((ihom K).map_id C))
    ((simplicialHomotopyPostcompose K η).h₁.trans ((ihom K).map_comp f g))

/-- Homotopies compatible with maps `q` of the sources and `r` of the targets have compatible
components. -/
private theorem component_map_edge {X Y X' Y' : SSet.{u}} {a b : X ⟶ Y} {a' b' : X' ⟶ Y'}
    (β : SSet.Homotopy a b) (β' : SSet.Homotopy a' b') {q : X ⟶ X'} {r : Y ⟶ Y'}
    (h : β.h ≫ r = q ▷ Δ[1] ≫ β'.h) (x : X _⦋0⦌) :
    ((Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy x).map r).edge =
      (Edge.ofSimplicialObjectHomotopy β'.toSimplicialObjectHomotopy (q.app (op ⦋0⦌) x)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, simplicialHomotopy_component_yoneda,
    simplicialHomotopy_component_yoneda, Category.assoc, h, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]

/-- The transformation `βᴷ` is compatible with evaluation at the vertices of `K`. -/
private theorem postcompose_h_evalAtVertex {X Y : SSet.{u}} {a b : X ⟶ Y} (β : SSet.Homotopy a b)
    {K : SSet.{u}} (k : K _⦋0⦌) :
    (simplicialHomotopyPostcompose K β).h ≫ evalAtVertex k Y =
      evalAtVertex k X ▷ Δ[1] ≫ β.h := by
  change curry (_ ≫ β.h) ≫ evalAtVertex k Y = _
  rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  congr 1

/-- The construction of `βᴷ` is natural in the homotopy `β`. -/
private theorem postcompose_h_naturality {X Y X' Y' : SSet.{u}} {a b : X ⟶ Y} {a' b' : X' ⟶ Y'}
    (β : SSet.Homotopy a b) (β' : SSet.Homotopy a' b') {q : X ⟶ X'} {r : Y ⟶ Y'}
    (h : β.h ≫ r = q ▷ Δ[1] ≫ β'.h) (K : SSet.{u}) :
    (simplicialHomotopyPostcompose K β).h ≫ (ihom K).map r =
      (ihom K).map q ▷ Δ[1] ≫ (simplicialHomotopyPostcompose K β').h := by
  change curry (_ ≫ β.h) ≫ (ihom K).map r = _ ≫ curry (_ ≫ β'.h)
  rw [← curry_natural_right, ← curry_natural_left, Category.assoc, h]
  simp only [← Category.assoc]
  congr 2

/-- The construction of `βᴷ` is natural in `K`. -/
private theorem postcompose_h_pre {X Y : SSet.{u}} {a b : X ⟶ Y} (β : SSet.Homotopy a b)
    {K M : SSet.{u}} (m : M ⟶ K) :
    (simplicialHomotopyPostcompose K β).h ≫ (pre m).app Y =
      (pre m).app X ▷ Δ[1] ≫ (simplicialHomotopyPostcompose M β).h := by
  change curry (_ ≫ β.h) ≫ (pre m).app Y = _ ≫ curry (_ ≫ β.h)
  rw [curry_pre_app, ← curry_natural_left]
  simp only [← Category.assoc]
  congr 2

/-- The value at a vertex `k` of the component of `βᴷ` at a diagram `w` is the component of `β` at
`w(k)`. -/
private theorem homotopy_postcompose_component {X Y : SSet.{u}} {a b : X ⟶ Y}
    (β : SSet.Homotopy a b) {K : SSet.{u}} (w : ((ihom K).obj X) _⦋0⦌) (k : K _⦋0⦌) :
    ((Edge.ofSimplicialObjectHomotopy
        (simplicialHomotopyPostcompose K β).toSimplicialObjectHomotopy w).map
      (evalAtVertex k Y)).edge =
      (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy
        ((evalAtVertex k X).app (op ⦋0⦌) w)).edge :=
  component_map_edge _ β (postcompose_h_evalAtVertex β k) w

omit [C.Quasicategory] [D.Quasicategory] in
/-- The value at `k` of a component of `ηᴷ` is a component of `η`. -/
theorem AdjunctionUnitTransformation.postcompose_component (η : AdjunctionUnitTransformation f g)
    {K : SSet.{u}} (w : ((ihom K).obj C) _⦋0⦌) (k : K _⦋0⦌) :
    (((η.postcompose K).component w).map (evalAtVertex k C)).edge =
      (η.component ((evalAtVertex k C).app (op ⦋0⦌) w)).edge :=
  homotopy_postcompose_component η w k

omit [C.Quasicategory] [D.Quasicategory] in
/-- Evaluation at a vertex `l` of `L` sends the component of `(ηᴸ)ᴷ` at a family `w` of diagrams to
the component of `ηᴷ` at the family `k ↦ w(k)(l)`. -/
theorem AdjunctionUnitTransformation.postcompose_postcompose_component
    (η : AdjunctionUnitTransformation f g) {K L : SSet.{u}}
    (w : ((ihom K).obj ((ihom L).obj C)) _⦋0⦌) (l : L _⦋0⦌) :
    ((((η.postcompose L).postcompose K).component w).map ((ihom K).map (evalAtVertex l C))).edge =
      ((η.postcompose K).component (((ihom K).map (evalAtVertex l C)).app (op ⦋0⦌) w)).edge :=
  component_map_edge ((η.postcompose L).postcompose K) (η.postcompose K)
    (postcompose_h_naturality (η.postcompose L) η (postcompose_h_evalAtVertex η l) K) w

omit [C.Quasicategory] [D.Quasicategory] in
/-- Restriction along `m : M ⟶ K` sends the component of `ηᴷ` at a diagram `w` to the component of
`ηᴹ` at the restriction of `w`. -/
theorem AdjunctionUnitTransformation.postcompose_component_pre
    (η : AdjunctionUnitTransformation f g) {K M : SSet.{u}} (m : M ⟶ K)
    (w : ((ihom K).obj C) _⦋0⦌) :
    (((η.postcompose K).component w).map ((pre m).app C)).edge =
      ((η.postcompose M).component (((pre m).app C).app (op ⦋0⦌) w)).edge :=
  component_map_edge (η.postcompose K) (η.postcompose M) (postcompose_h_pre η m) w

omit [C.Quasicategory] [D.Quasicategory] in
/-- Invertibility of a composite of edges depends only on the underlying simplices. -/
private theorem isIso_comp_of_edge_eq {x y z x' y' z' : C _⦋0⦌} {a : Edge x y} {b : Edge y z}
    {a' : Edge x' y'} {b' : Edge y' z'} (ha : a.edge = a'.edge) (hb : b.edge = b'.edge)
    (h : IsIso (homMk a' ≫ homMk b')) : IsIso (homMk a ≫ homMk b) := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg (C.δ 1) ha).trans a'.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg (C.δ 0) ha).trans a'.tgt_eq)
  obtain rfl : z = z' := b.tgt_eq.symm.trans ((congrArg (C.δ 0) hb).trans b'.tgt_eq)
  rwa [Edge.ext ha, Edge.ext hb]

omit [C.Quasicategory] [D.Quasicategory] in
/-- The transformation of functors of homotopy categories given by a counit. -/
private def ordinaryCounit (ε : SSet.Homotopy (g ≫ f) (𝟙 D)) :
    mapHomotopyCategory g ⋙ mapHomotopyCategory f ⟶ 𝟭 D.HomotopyCategory :=
  SSet.Truncated.HomotopyCategory.mkNatTrans
    (fun x ↦ homMk (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy x)) (by
      intro x y e
      let e' : D.Edge x y := Edge.mk e.edge e.src_eq e.tgt_eq
      let h := ε.toSimplicialObjectHomotopy
      change homMk ((e'.map g).map f) ≫ homMk (Edge.ofSimplicialObjectHomotopy h y) =
        homMk (Edge.ofSimplicialObjectHomotopy h x) ≫ homMk e'
      have he : e'.map (𝟙 D) = e' := by ext; rfl
      rw [show (e'.map g).map f = e'.map (g ≫ f) from rfl]
      nth_rw 2 [← he]
      exact (homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy h e')).trans
        (homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy' h e')).symm)

omit [C.Quasicategory] [D.Quasicategory] in
/-- There is a transformation `ε` from `g ≫ f` to the identity such that the triangle composites
`f(η) ≫ ε` and `η ≫ g(ε)` are equivalences at every object. By `IsUnit.hasPointwiseCounit`, the unit
of an adjunction has this property. The composites need not be homotopic to the identity. -/
def AdjunctionUnitTransformation.HasPointwiseCounit (η : AdjunctionUnitTransformation f g) : Prop :=
  ∃ ε : SSet.Homotopy (g ≫ f) (𝟙 D),
    (∀ c : C _⦋0⦌, IsIso (homMk ((η.component c).map f) ≫
      homMk (Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy (f.app (op ⦋0⦌) c)))) ∧
    ∀ d : D _⦋0⦌, IsIso (homMk (η.component (g.app (op ⦋0⦌) d)) ≫
      homMk ((Edge.ofSimplicialObjectHomotopy ε.toSimplicialObjectHomotopy d).map g))

/-- The unit of an adjunction has a pointwise counit. -/
theorem AdjunctionUnitTransformation.IsUnit.hasPointwiseCounit
    {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit) : η.HasPointwiseCounit := by
  obtain ⟨ε, hε⟩ := exists_counit
    ((isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).2 ⟨η, hη⟩)
  obtain ⟨h₁, h₂⟩ := isIso_triangles_of_bijective (ordinaryUnit η) (ordinaryCounit ε)
    (bijective_ordinaryUnit η hη) (fun c d ↦ by
      induction c using HomotopyCategory.rec with | mk c => ?_
      induction d using HomotopyCategory.rec with | mk d => ?_
      exact hε c d)
  exact ⟨ε, fun c ↦ h₁ (HomotopyCategory.mk c), fun d ↦ h₂ (HomotopyCategory.mk d)⟩

/-- A pointwise counit `ε` of `η` induces a pointwise counit `εᴷ` of `ηᴷ`. -/
theorem AdjunctionUnitTransformation.HasPointwiseCounit.postcompose
    {η : AdjunctionUnitTransformation f g} (hη : η.HasPointwiseCounit) (K : SSet.{u}) :
    (η.postcompose K).HasPointwiseCounit := by
  obtain ⟨ε, h₁, h₂⟩ := hη
  let εK : SSet.Homotopy ((ihom K).map g ≫ (ihom K).map f) (𝟙 ((ihom K).obj D)) :=
    simplicialHomotopyOfCylinder (simplicialHomotopyPostcompose K ε).h
      ((simplicialHomotopyPostcompose K ε).h₀.trans ((ihom K).map_comp g f))
      ((simplicialHomotopyPostcompose K ε).h₁.trans ((ihom K).map_id D))
  have hev {X Y : SSet.{u}} (a : X ⟶ Y) (k : K _⦋0⦌) {n : ℕ} (x : ((ihom K).obj X) _⦋n⦌) :
      (evalAtVertex k Y).app (op ⦋n⦌) (((ihom K).map a).app (op ⦋n⦌) x) =
        a.app (op ⦋n⦌) ((evalAtVertex k X).app (op ⦋n⦌) x) :=
    ConcreteCategory.congr_hom (congr_app (ihom_map_comp_evalAtVertex k a) (op ⦋n⦌)) x
  refine ⟨εK, fun w ↦ ?_, fun w ↦ ?_⟩
  · refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 fun k ↦ ?_
    rw [Functor.map_comp]
    refine isIso_comp_of_edge_eq
      (a := (((η.postcompose K).component w).map ((ihom K).map f)).map (evalAtVertex k D))
      (b := (Edge.ofSimplicialObjectHomotopy εK.toSimplicialObjectHomotopy
        (((ihom K).map f).app _ w)).map (evalAtVertex k D)) ?_ ?_
      (h₁ ((evalAtVertex k C).app (op ⦋0⦌) w))
    · exact (hev f k _).trans (congrArg (f.app _) (η.postcompose_component w k))
    · refine (homotopy_postcompose_component ε _ k).trans ?_
      rw [hev]
  · refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_iff _).2 fun k ↦ ?_
    rw [Functor.map_comp]
    refine isIso_comp_of_edge_eq
      (a := ((η.postcompose K).component (((ihom K).map g).app _ w)).map (evalAtVertex k C))
      (b := ((Edge.ofSimplicialObjectHomotopy εK.toSimplicialObjectHomotopy w).map
        ((ihom K).map g)).map (evalAtVertex k C)) ?_ ?_
      (h₂ ((evalAtVertex k D).app (op ⦋0⦌) w))
    · refine (η.postcompose_component _ k).trans ?_
      rw [hev]
    · exact (hev g k _).trans (congrArg (g.app _) (homotopy_postcompose_component ε w k))

omit [C.Quasicategory] [D.Quasicategory] in
/-- A transformation `η` with a pointwise counit is the unit of an adjunction between the homotopy
categories. -/
theorem AdjunctionUnitTransformation.HasPointwiseCounit.exists_adjunction
    {η : AdjunctionUnitTransformation f g} (hη : η.HasPointwiseCounit) :
    ∃ adj : mapHomotopyCategory f ⊣ mapHomotopyCategory g,
      ∀ c : C _⦋0⦌, adj.unit.app (HomotopyCategory.mk c) = homMk (η.component c) := by
  obtain ⟨ε, h₁, h₂⟩ := hη
  obtain ⟨adj, hadj⟩ := exists_adjunction_of_isIso_triangles (ordinaryUnit η) (ordinaryCounit ε)
    (fun c ↦ h₁ c.as.as) (fun d ↦ h₂ d.as.as)
  refine ⟨adj, fun c ↦ ?_⟩
  rw [hadj]
  rfl

/-- **Adjunctions on functor categories.** Let `η` be the unit of an adjunction between `f` and `g`.
For every simplicial set `K`, the transformation `ηᴷ` is the unit of an adjunction between the
homotopy categories of `Fun(K, C)` and `Fun(K, D)`. -/
theorem AdjunctionUnitTransformation.exists_adjunction_postcompose
    (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) (K : SSet.{u}) :
    ∃ adj : mapHomotopyCategory ((ihom K).map f) ⊣ mapHomotopyCategory ((ihom K).map g),
      ∀ w : ((ihom K).obj C) _⦋0⦌,
        adj.unit.app (HomotopyCategory.mk w) = homMk ((η.postcompose K).component w) :=
  (hη.hasPointwiseCounit.postcompose K).exists_adjunction

end

end HigherToposTheory
