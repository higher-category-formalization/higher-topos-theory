module

public import HigherToposTheory.Chapter1.MappingSpaces
public import HigherToposTheory.Chapter5.LeftFibrationTransport
import all HigherToposTheory.Chapter5.SpaceTensorEnrichedComparison
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
import HigherToposTheory.Chapter1.LocalizedKanMaps
import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# Squares, units, associativity and opposites for composition of mapping spaces

`cylinderPostcomposition x y z` is the composition map
`Map(x, y) × Map(y, z) ⟶ Map(x, z)` of an ∞-category, defined by lifting in a left fibration.
We show in the homotopy category of spaces, for families over a simplicial set `B`:

* the two composites of a family of squares agree (`cylinderPostcomposition_square`);
* constant families are units (`cylinderPostcomposition_constant`,
  `constantCylinder_cylinderPostcomposition`);
* the composition is associative (`cylinderPostcomposition_assoc`);
* on edges it is the composition of the homotopy category (`cylinderPostcomposition_edgeFamily`,
  `toKan_map_edgeFamily_iff`);
* the opposite of the composition of `C` is the composition of `C.op`
  (`cylinderPostcomposition_op`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {B C : SSet.{u}}

/-! ### Squares -/

/-- The maps of squares induced by a monotone map, with a parameter. -/
private def reparametrize (σ : Fin 2 × Fin 2 →o Fin 2 × Fin 2) (B : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ (B ⊗ Δ[1]) ⟶ Δ[1] ⊗ (B ⊗ Δ[1]) where
  app _ := ↾fun p ↦
    let q := σ.comp ((stdSimplex.asOrderHom p.1).prod (stdSimplex.asOrderHom p.2.2))
    (stdSimplex.objMk (OrderHom.fst.comp q), (p.2.1, stdSimplex.objMk (OrderHom.snd.comp q)))
  naturality _ _ _ := rfl

/-- The lower triangle of a square. -/
private def lowerTriangle : Fin 2 × Fin 2 →o Fin 2 × Fin 2 where
  toFun p := (p.1, min p.1 p.2)
  monotone' _ _ h := ⟨h.1, min_le_min h.1 h.2⟩

/-- The upper triangle of a square. -/
private def upperTriangle : Fin 2 × Fin 2 →o Fin 2 × Fin 2 where
  toFun p := (min p.1 p.2, p.1)
  monotone' _ _ h := ⟨min_le_min h.1 h.2, h.1⟩

/-- The diagonal of the square, with a parameter. -/
private def squareDiagonal (B : SSet.{u}) : (Δ[1] : SSet.{u}) ⊗ B ⟶ Δ[1] ⊗ (B ⊗ Δ[1]) :=
  lift (fst _ _) (lift (snd _ _) (fst _ _))

private theorem square_ext {T : SSet.{u}} {f g : T ⟶ (Δ[1] : SSet.{u}) ⊗ (B ⊗ Δ[1])}
    (h₁ : ∀ n (t : T _⦋n⦌) i, ((f.app _ t).1 : Δ[1] _⦋n⦌) i = (g.app _ t).1 i)
    (h₂ : ∀ n (t : T _⦋n⦌), (f.app _ t).2.1 = (g.app _ t).2.1)
    (h₃ : ∀ n (t : T _⦋n⦌) i, ((f.app _ t).2.2 : Δ[1] _⦋n⦌) i = (g.app _ t).2.2 i) :
    f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro t
  exact Prod.ext (stdSimplex.ext _ _ (h₁ n t)) (Prod.ext (h₂ n t) (stdSimplex.ext _ _ (h₃ n t)))

private theorem lower_zero : leftCylinderEndpoint 0 (B ⊗ Δ[1]) ≫ reparametrize lowerTriangle B =
    fst B Δ[1] ≫ SSet.ι₀ ≫ leftCylinderEndpoint 0 (B ⊗ Δ[1]) :=
  square_ext (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ min_eq_left (Fin.zero_le _))

private theorem lower_one : leftCylinderEndpoint 1 (B ⊗ Δ[1]) ≫ reparametrize lowerTriangle B =
    leftCylinderEndpoint 1 (B ⊗ Δ[1]) :=
  square_ext (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ min_eq_right (Fin.le_last _))

private theorem lower_source : (Δ[1] : SSet.{u}) ◁ SSet.ι₀ ≫ reparametrize lowerTriangle B =
    Δ[1] ◁ SSet.ι₀ :=
  square_ext (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ min_eq_right (Fin.zero_le _))

private theorem lower_target : (Δ[1] : SSet.{u}) ◁ SSet.ι₁ ≫ reparametrize lowerTriangle B =
    squareDiagonal B :=
  square_ext (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ min_eq_left (Fin.le_last _))

private theorem upper_zero : leftCylinderEndpoint 0 (B ⊗ Δ[1]) ≫ reparametrize upperTriangle B =
    fst B Δ[1] ≫ SSet.ι₀ ≫ leftCylinderEndpoint 0 (B ⊗ Δ[1]) :=
  square_ext (fun _ _ _ ↦ min_eq_left (Fin.zero_le _)) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

private theorem upper_one : leftCylinderEndpoint 1 (B ⊗ Δ[1]) ≫ reparametrize upperTriangle B =
    (β_ B (Δ[1] : SSet.{u})).hom ≫ Δ[1] ◁ SSet.ι₁ :=
  square_ext (fun _ _ _ ↦ min_eq_right (Fin.le_last _)) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

private theorem upper_source : (Δ[1] : SSet.{u}) ◁ SSet.ι₀ ≫ reparametrize upperTriangle B =
    (β_ (Δ[1] : SSet.{u}) B).hom ≫ leftCylinderEndpoint 0 (B ⊗ Δ[1]) :=
  square_ext (fun _ _ _ ↦ min_eq_right (Fin.zero_le _)) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

private theorem upper_target : (Δ[1] : SSet.{u}) ◁ SSet.ι₁ ≫ reparametrize upperTriangle B =
    squareDiagonal B :=
  square_ext (fun _ _ _ ↦ min_eq_left (Fin.le_last _)) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- A lift in the fixed-source fibration, given by its family of squares. -/
private def liftOfSquare {x y z : C _⦋0⦌} {a : B ⟶ cylinderMappingFiber x y}
    {b : B ⟶ cylinderMappingFiber y z} (G : (Δ[1] : SSet.{u}) ⊗ (B ⊗ Δ[1]) ⟶ C)
    (h : leftCylinderEndpoint 0 (B ⊗ Δ[1]) ≫ G = SSet.const x)
    (hb : leftCylinderEndpoint 1 (B ⊗ Δ[1]) ≫ G = cylinderFamilyPrism b)
    (ha : Δ[1] ◁ SSet.ι₀ ≫ G = (cylinderMappingFiberHomEquiv x y a).val) :
    CylinderTargetLift a b where
  lift := (fixedSourceArrowsHomEquiv x).symm ⟨G, h⟩
  target := by rw [← fixedSourceArrowsHomEquiv_target, Equiv.apply_symm_apply, hb]
  source := by
    apply (fixedSourceArrowsHomEquiv x).injective
    apply Subtype.ext
    rw [fixedSourceArrowsHomEquiv_naturality, Equiv.apply_symm_apply, cylinderToFixedSource_probe]
    exact ha

private theorem liftOfSquare_result {x y z : C _⦋0⦌} {a : B ⟶ cylinderMappingFiber x y}
    {b : B ⟶ cylinderMappingFiber y z} (G : (Δ[1] : SSet.{u}) ⊗ (B ⊗ Δ[1]) ⟶ C)
    (h : leftCylinderEndpoint 0 (B ⊗ Δ[1]) ≫ G = SSet.const x)
    (hb : leftCylinderEndpoint 1 (B ⊗ Δ[1]) ≫ G = cylinderFamilyPrism b)
    (ha : Δ[1] ◁ SSet.ι₀ ≫ G = (cylinderMappingFiberHomEquiv x y a).val)
    (c : B ⟶ cylinderMappingFiber x z)
    (hc : Δ[1] ◁ SSet.ι₁ ≫ G = (cylinderMappingFiberHomEquiv x z c).val) :
    (liftOfSquare G h hb ha).result = c := by
  have := cylinderToFixedSource_mono x z
  apply (cancel_mono (cylinderToFixedSource x z)).1
  apply (fixedSourceArrowsHomEquiv x).injective
  apply Subtype.ext
  rw [CylinderTargetLift.result_fixedSource, liftOfSquare, fixedSourceArrowsHomEquiv_naturality,
    Equiv.apply_symm_apply, cylinderToFixedSource_probe]
  exact hc

/-- **The two composites of a family of squares agree.** The map `G` is a family of squares over
`B`, with sides `a`, `b` and `a'`, `b'`. -/
theorem cylinderPostcomposition_square [C.Quasicategory] {x y y' z : C _⦋0⦌}
    (G : (Δ[1] : SSet.{u}) ⊗ (B ⊗ Δ[1]) ⟶ C)
    (a : B ⟶ cylinderMappingFiber x y) (b : B ⟶ cylinderMappingFiber y z)
    (a' : B ⟶ cylinderMappingFiber x y') (b' : B ⟶ cylinderMappingFiber y' z)
    (ha : Δ[1] ◁ SSet.ι₀ ≫ G = (cylinderMappingFiberHomEquiv x y a).val)
    (hb : leftCylinderEndpoint 1 (B ⊗ Δ[1]) ≫ G = cylinderFamilyPrism b)
    (ha' : leftCylinderEndpoint 0 (B ⊗ Δ[1]) ≫ G = cylinderFamilyPrism a')
    (hb' : Δ[1] ◁ SSet.ι₁ ≫ G = (cylinderMappingFiberHomEquiv y' z b').val) :
    toKanHomotopyCategory.map (lift a b ≫ cylinderPostcomposition x y z) =
      toKanHomotopyCategory.map (lift a' b' ≫ cylinderPostcomposition x y' z) := by
  have hx : fst B Δ[1] ≫ SSet.ι₀ ≫ leftCylinderEndpoint 0 (B ⊗ Δ[1]) ≫ G = SSet.const x := by
    rw [ha', cylinderFamilyPrism_zero, SSet.comp_const]
  have h₀ : leftCylinderEndpoint 0 B ≫ squareDiagonal B ≫ G = SSet.const x := by
    have h : leftCylinderEndpoint 0 B ≫ squareDiagonal B =
        SSet.ι₀ ≫ leftCylinderEndpoint 0 (B ⊗ Δ[1]) :=
      square_ext (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rw [reassoc_of% h, ha', cylinderFamilyPrism_zero]
  have h₁ : leftCylinderEndpoint 1 B ≫ squareDiagonal B ≫ G = SSet.const z := by
    have h : leftCylinderEndpoint 1 B ≫ squareDiagonal B =
        SSet.ι₁ ≫ leftCylinderEndpoint 1 (B ⊗ Δ[1]) :=
      square_ext (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rw [reassoc_of% h, hb, cylinderFamilyPrism_one]
  let d := (cylinderMappingFiberHomEquiv x z).symm ⟨squareDiagonal B ≫ G, h₀, h₁⟩
  have hd : (cylinderMappingFiberHomEquiv x z d).val = squareDiagonal B ≫ G := by
    rw [Equiv.apply_symm_apply]
  have hl := liftOfSquare_result (a := a) (b := b) (reparametrize lowerTriangle B ≫ G)
    (by rw [← Category.assoc, lower_zero]; simpa only [Category.assoc] using hx)
    (by rw [← Category.assoc, lower_one, hb]) (by rw [← Category.assoc, lower_source, ha]) d
    (by rw [← Category.assoc, lower_target, hd])
  have hu := liftOfSquare_result (a := a') (b := b') (reparametrize upperTriangle B ≫ G)
    (by rw [← Category.assoc, upper_zero]; simpa only [Category.assoc] using hx)
    (by rw [← Category.assoc, upper_one, Category.assoc, hb', cylinderFamilyPrism])
    (by rw [← Category.assoc, upper_source, Category.assoc, ha', cylinderFamilyPrism,
      SymmetricCategory.symmetry_assoc]) d
    (by rw [← Category.assoc, upper_target, hd])
  rw [← CylinderTargetLift.result_class, hl, ← hu, CylinderTargetLift.result_class]

/-! ### Units and associativity -/

/-- Constant families of edges are right units. -/
theorem cylinderPostcomposition_constant [C.Quasicategory] {x y : C _⦋0⦌}
    (a : B ⟶ cylinderMappingFiber x y) :
    toKanHomotopyCategory.map (lift a (constantCylinder B y) ≫ cylinderPostcomposition x y y) =
      toKanHomotopyCategory.map a := by
  let l : CylinderTargetLift a (constantCylinder B y) :=
    { lift := fst B Δ[1] ≫ a ≫ cylinderToFixedSource x y
      target := by
        rw [Category.assoc, Category.assoc, cylinderToFixedSource_target, SSet.comp_const,
          SSet.comp_const, cylinderFamilyPrism_constantCylinder]
      source := by rw [SSet.ι₀_fst_assoc] }
  have := cylinderToFixedSource_mono x y
  have hl : l.result = a := by
    apply (cancel_mono (cylinderToFixedSource x y)).1
    rw [l.result_fixedSource, SSet.ι₁_fst_assoc]
  rw [← l.result_class, hl]

private theorem toKan_map_eq_iff_geometric {A M : SSet.{u}} [M.KanComplex] {f g : A ⟶ M} :
    toKanHomotopyCategory.map f = toKanHomotopyCategory.map g ↔
      toSimplicialGeometricHomotopyCategory.map f =
        toSimplicialGeometricHomotopyCategory.map g :=
  (toKanHomotopyCategory_map_eq_iff_homotopy _ _).trans
    (map_into_kan_eq_iff_homotopy_of_geometric_localization _ _ _).symm

/-- Composition is the transport in the fibration of arrows with a fixed source. -/
private theorem transport_fixedSource [C.Quasicategory] {x y z : C _⦋0⦌}
    (a : B ⟶ cylinderMappingFiber x y) (b : B ⟶ cylinderMappingFiber y z) :
    toSimplicialGeometricHomotopyCategory.map (lift (a ≫ (fixedSourceTargetFiberIso x y).inv) b ≫
      vertexFibreTransport (leftFibrations_fixedSourceArrowsTarget x) y z) =
    toSimplicialGeometricHomotopyCategory.map
      ((lift a b ≫ cylinderPostcomposition x y z) ≫ (fixedSourceTargetFiberIso x z).inv) := by
  let hq := leftFibrations_fixedSourceArrowsTarget x
  have := cylinderMappingFiber_kanComplex x z
  obtain ⟨L⟩ := VertexFibreTransport.nonempty hq (a ≫ (fixedSourceTargetFiberIso x y).inv) b
  let l : CylinderTargetLift a b :=
    { lift := L.lift
      target := L.target
      source := by rw [L.source, Category.assoc, cylinderToFixedSource] }
  have hl : L.result = l.result ≫ (fixedSourceTargetFiberIso x z).inv := by
    apply vertexFibre_hom_ext
    rw [L.result_inclusion, Category.assoc]
    exact l.result_fixedSource.symm
  rw [← L.result_class hq, hl, Functor.map_comp, toKan_map_eq_iff_geometric.1 l.result_class,
    ← Functor.map_comp]

private theorem geometric_lift_congr_left {X Y Z : SSet.{u}} {f f' : B ⟶ X}
    (h : toSimplicialGeometricHomotopyCategory.map f =
      toSimplicialGeometricHomotopyCategory.map f') (g : B ⟶ Y) (m : X ⊗ Y ⟶ Z) :
    toSimplicialGeometricHomotopyCategory.map (lift f g ≫ m) =
      toSimplicialGeometricHomotopyCategory.map (lift f' g ≫ m) := by
  have hl (k : B ⟶ X) : lift k g ≫ m = lift (𝟙 B) g ≫ k ▷ Y ≫ m := by
    rw [lift_whiskerRight_assoc, Category.id_comp]
  simp only [hl, Functor.map_comp, geometric_map_whiskerRight h]

private theorem geometric_lift_congr_right {X Y Z : SSet.{u}} (f : B ⟶ X) {g g' : B ⟶ Y}
    (h : toSimplicialGeometricHomotopyCategory.map g =
      toSimplicialGeometricHomotopyCategory.map g') (m : X ⊗ Y ⟶ Z) :
    toSimplicialGeometricHomotopyCategory.map (lift f g ≫ m) =
      toSimplicialGeometricHomotopyCategory.map (lift f g' ≫ m) := by
  have hl (k : B ⟶ Y) : lift f k ≫ m = lift k f ≫ (β_ Y X).hom ≫ m := by
    rw [← Category.assoc, lift_braiding_hom]
  rw [hl, hl, geometric_lift_congr_left h]

/-- Composition of families of edges respects equality in the homotopy category of spaces. -/
theorem cylinderPostcomposition_congr [C.Quasicategory] {x y z : C _⦋0⦌}
    {a a' : B ⟶ cylinderMappingFiber x y} {b b' : B ⟶ cylinderMappingFiber y z}
    (ha : toKanHomotopyCategory.map a = toKanHomotopyCategory.map a')
    (hb : toKanHomotopyCategory.map b = toKanHomotopyCategory.map b') :
    toKanHomotopyCategory.map (lift a b ≫ cylinderPostcomposition x y z) =
      toKanHomotopyCategory.map (lift a' b' ≫ cylinderPostcomposition x y z) := by
  have := cylinderMappingFiber_kanComplex x y
  have := cylinderMappingFiber_kanComplex y z
  have := cylinderMappingFiber_kanComplex x z
  rw [toKan_map_eq_iff_geometric] at ha hb ⊢
  exact (geometric_lift_congr_left ha _ _).trans (geometric_lift_congr_right _ hb _)

/-- Composition of families of edges is associative in the homotopy category. -/
theorem cylinderPostcomposition_assoc [C.Quasicategory] {w x y z : C _⦋0⦌}
    (a : B ⟶ cylinderMappingFiber w x) (b : B ⟶ cylinderMappingFiber x y)
    (c : B ⟶ cylinderMappingFiber y z) :
    toKanHomotopyCategory.map (lift (lift a b ≫ cylinderPostcomposition w x y) c ≫
        cylinderPostcomposition w y z) =
      toKanHomotopyCategory.map (lift a (lift b c ≫ cylinderPostcomposition x y z) ≫
        cylinderPostcomposition w x z) := by
  let hq := leftFibrations_fixedSourceArrowsTarget w
  have := cylinderMappingFiber_kanComplex w z
  have h := vertexFibreTransport_comp hq (a ≫ (fixedSourceTargetFiberIso w x).inv) b c
  rw [geometric_lift_congr_left (transport_fixedSource a b), transport_fixedSource,
    transport_fixedSource, Functor.map_comp, Functor.map_comp _ _
      (fixedSourceTargetFiberIso w z).inv, cancel_mono] at h
  exact toKan_map_eq_iff_geometric.2 h.symm

/-! ### Edges -/

/-- The constant family of identities, as a family of edges. -/
theorem constantCylinder_val (B : SSet.{u}) (y : C _⦋0⦌) :
    (cylinderMappingFiberHomEquiv y y (constantCylinder B y)).val = SSet.const y := by
  apply (cancel_epi (β_ B (Δ[1] : SSet.{u})).hom).1
  rw [SSet.comp_const]
  exact cylinderFamilyPrism_constantCylinder B y

/-- Constant families of edges are left units. -/
theorem constantCylinder_cylinderPostcomposition [C.Quasicategory] {x y : C _⦋0⦌}
    (a : B ⟶ cylinderMappingFiber x y) :
    toKanHomotopyCategory.map (lift (constantCylinder B x) a ≫ cylinderPostcomposition x x y) =
      toKanHomotopyCategory.map a := by
  rw [cylinderPostcomposition_square (snd _ _ ≫ cylinderFamilyPrism a) (constantCylinder B x) a a
    (constantCylinder B y), cylinderPostcomposition_constant]
  · rw [whiskerLeft_snd_assoc, cylinderFamilyPrism_zero, SSet.comp_const, constantCylinder_val]
  · rw [leftCylinderEndpoint, lift_snd_assoc, Category.id_comp]
  · rw [leftCylinderEndpoint, lift_snd_assoc, Category.id_comp]
  · rw [whiskerLeft_snd_assoc, cylinderFamilyPrism_one, SSet.comp_const, constantCylinder_val]

/-- The constant family at an edge. -/
@[expose] def edgeFamily (B : SSet.{u}) {x y : C _⦋0⦌} (e : C.Edge x y) :
    B ⟶ cylinderMappingFiber x y :=
  SSet.const ((cylinderMappingFiberVertexEquiv x y).symm e)

@[reassoc (attr := simp)]
theorem comp_edgeFamily {D : SSet.{u}} (k : D ⟶ B) {x y : C _⦋0⦌} (e : C.Edge x y) :
    k ≫ edgeFamily B e = edgeFamily D e :=
  SSet.comp_const _ _

private theorem vertexEquiv_edge (x y : C _⦋0⦌) (f : (Δ[0] : SSet.{u}) ⟶ cylinderMappingFiber x y) :
    (cylinderMappingFiberVertexEquiv x y (SSet.yonedaEquiv f)).edge =
      SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (cylinderMappingFiberHomEquiv x y f).val) := by
  rw [cylinderMappingFiberHomEquiv_uncurry, MonoidalClosed.uncurry_eq]
  change ((ihom.ev (Δ[1] : SSet.{u})).app C).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), _) =
    ((ihom.ev (Δ[1] : SSet.{u})).app C).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), _)
  congr 2
  let g := f ≫ cylinderMappingFiberInclusion x y
  change ((ihom (Δ[1] : SSet.{u})).obj C).map (SimplexCategory.σ (0 : Fin 1)).op
    (g.app _ (stdSimplex.objEquiv.symm (𝟙 _))) = g.app _ _
  rw [← NatTrans.naturality_apply]
  congr 1
  exact stdSimplex.ext _ _ fun i ↦ Subsingleton.elim (α := Fin 1) _ _

/-- The family of edges underlying the constant family at an edge. -/
theorem edgeFamily_val (B : SSet.{u}) {x y : C _⦋0⦌} (e : C.Edge x y) :
    (cylinderMappingFiberHomEquiv x y (edgeFamily B e)).val =
      fst Δ[1] B ≫ SSet.yonedaEquiv.symm e.edge := by
  let f : (Δ[0] : SSet.{u}) ⟶ cylinderMappingFiber x y := edgeFamily Δ[0] e
  have h := vertexEquiv_edge x y f
  have hf : SSet.yonedaEquiv f = (cylinderMappingFiberVertexEquiv x y).symm e :=
    SSet.yonedaEquiv_const _
  rw [hf, Equiv.apply_symm_apply] at h
  rw [← comp_edgeFamily (stdSimplex.isTerminalObj₀.from B), cylinderMappingFiberHomEquiv_naturality,
    h, Equiv.symm_apply_apply, ← Category.assoc]
  congr 1

private theorem edgeFamily_prism (B : SSet.{u}) {x y : C _⦋0⦌} (e : C.Edge x y) :
    cylinderFamilyPrism (edgeFamily B e) = snd B Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
  rw [cylinderFamilyPrism, edgeFamily_val, braiding_hom_fst_assoc]

private theorem hom_stdSimplex_ext {T : SSet.{u}} {n : ℕ} {f g : T ⟶ (Δ[n] : SSet.{u})}
    (h : ∀ m (t : T _⦋m⦌) i, (f.app _ t : Δ[n] _⦋m⦌) i = (g.app _ t : Δ[n] _⦋m⦌) i) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro t
  exact stdSimplex.ext _ _ (h m t)

private theorem homotopy_const_iff {M : SSet.{u}} (v w : M _⦋0⦌) :
    Nonempty (SSet.Homotopy (SSet.const v : (Δ[0] : SSet.{u}) ⟶ M) (SSet.const w)) ↔
      Nonempty (M.Edge v w) := by
  constructor
  · rintro ⟨H⟩
    let k : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
    have hk (i j : Fin 2) (hij : Fin.succAbove i 0 = j) :
        stdSimplex.map (SimplexCategory.δ i) ≫ k = lift (𝟙 _)
          (SSet.const (stdSimplex.obj₀Equiv.symm j)) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · subst hij
        simp only [k, Category.assoc, lift_snd, Category.comp_id]
        exact hom_stdSimplex_ext fun _ t i ↦
          congrArg (Fin.succAbove _) (Subsingleton.elim (α := Fin 1) (t i) 0)
    have h (i : Fin 2) (j : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])
        (hj : stdSimplex.map (SimplexCategory.δ i) ≫ k = j) (u : M _⦋0⦌)
        (hu : j ≫ H.h = SSet.const u) :
        M.map (SimplexCategory.δ i).op (SSet.yonedaEquiv (k ≫ H.h)) = u := by
      rw [SSet.yonedaEquiv_naturality, ← Category.assoc, hj, hu, SSet.yonedaEquiv_const]
    exact ⟨Edge.mk (SSet.yonedaEquiv (k ≫ H.h))
      (h 1 SSet.ι₀ (hk 1 0 rfl) v H.h₀) (h 0 SSet.ι₁ (hk 0 1 rfl) w H.h₁)⟩
  · rintro ⟨e⟩
    have h (i j : Fin 2) (hij : Fin.succAbove i 0 = j) (u : M _⦋0⦌)
        (hu : M.map (SimplexCategory.δ i).op e.edge = u) :
        lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ snd _ _ ≫
          SSet.yonedaEquiv.symm e.edge = SSet.const u := by
      subst hij
      rw [lift_snd_assoc, ← hu]
      refine Eq.trans ?_ ((SSet.yonedaEquiv_symm_naturality_left (SimplexCategory.δ i)
        e.edge).trans (SSet.yonedaEquiv_symm_zero _))
      congr 1
      exact hom_stdSimplex_ext fun _ t i ↦
        congrArg (Fin.succAbove _) (Subsingleton.elim (α := Fin 1) 0 (t i))
    exact ⟨simplicialHomotopyOfCylinder (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge)
      (h 1 0 rfl v e.src_eq) (h 0 1 rfl w e.tgt_eq)⟩

/-- The class of the constant family at an edge is the class of the edge in the homotopy
category. -/
theorem toKan_map_edgeFamily_iff [C.Quasicategory] {x y : C _⦋0⦌} (e e' : C.Edge x y) :
    toKanHomotopyCategory.map (edgeFamily Δ[0] e) =
        toKanHomotopyCategory.map (edgeFamily Δ[0] e') ↔
      SSet.HomotopyCategory.homMk e = SSet.HomotopyCategory.homMk e' := by
  have := cylinderMappingFiber_kanComplex x y
  rw [toKanHomotopyCategory_map_eq_iff_homotopy, homMk_eq_iff_nonempty_cylinderMappingFiberEdge]
  exact homotopy_const_iff _ _

/-- The square with vertices `0`, `1`, `2`, `2`. -/
private def degenerateSquare : Fin 2 × Fin 2 →o Fin 3 where
  toFun p := if p.2 = 1 then 2 else p.1.castSucc
  monotone' := by decide

private def degenerateSquareMap (B : SSet.{u}) : (Δ[1] : SSet.{u}) ⊗ (B ⊗ Δ[1]) ⟶ Δ[2] where
  app _ := ↾fun p ↦ stdSimplex.objMk
    (degenerateSquare.comp ((stdSimplex.asOrderHom p.1).prod (stdSimplex.asOrderHom p.2.2)))
  naturality _ _ _ := rfl

/-- The composite of the constant families at two edges is the constant family at a composite. -/
theorem cylinderPostcomposition_edgeFamily [C.Quasicategory] {x y z : C _⦋0⦌}
    {e : C.Edge x y} {f : C.Edge y z} {g : C.Edge x z} (h : Edge.CompStruct e f g) (B : SSet.{u}) :
    toKanHomotopyCategory.map
        (lift (edgeFamily B e) (edgeFamily B f) ≫ cylinderPostcomposition x y z) =
      toKanHomotopyCategory.map (edgeFamily B g) := by
  let S : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm h.simplex
  have hS (i : Fin 3) (k : C _⦋1⦌) (hk : C.map (SimplexCategory.δ i).op h.simplex = k) :
      SSet.yonedaEquiv.symm k = stdSimplex.map (SimplexCategory.δ i) ≫ S := by
    rw [← hk]
    exact (SSet.yonedaEquiv_symm_naturality_left _ _).symm
  have he := hS 2 _ h.d₂
  have hf := hS 0 _ h.d₀
  have hg := hS 1 _ h.d₁
  have hz : leftCylinderEndpoint 1 (Δ[1] ⊗ B) ≫ fst _ _ ≫ SSet.yonedaEquiv.symm f.edge =
      SSet.const z := by
    rw [← edgeFamily_val]
    exact (cylinderMappingFiberHomEquiv y z (edgeFamily (Δ[1] ⊗ B) f)).property.2
  rw [cylinderPostcomposition_square (degenerateSquareMap B ≫ S) (edgeFamily B e) (edgeFamily B f)
    (edgeFamily B g) (constantCylinder B z), cylinderPostcomposition_constant]
  · rw [edgeFamily_val, he, ← Category.assoc, ← Category.assoc]
    congr 1
    exact hom_stdSimplex_ext fun _ t i ↦
      (by decide : ∀ p, degenerateSquare (p, 0) = Fin.succAbove 2 p) (t.1 i)
  · rw [edgeFamily_prism, hf, ← Category.assoc, ← Category.assoc]
    congr 1
    exact hom_stdSimplex_ext fun _ t i ↦
      (by decide : ∀ q, degenerateSquare (1, q) = Fin.succAbove 0 q) (t.2 i)
  · rw [edgeFamily_prism, hg, ← Category.assoc, ← Category.assoc]
    congr 1
    exact hom_stdSimplex_ext fun _ t i ↦
      (by decide : ∀ q, degenerateSquare (0, q) = Fin.succAbove 1 q) (t.2 i)
  · rw [constantCylinder_val, ← hz, hf, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1

/-- The constant family at an identity. -/
theorem edgeFamily_id (B : SSet.{u}) (x : C _⦋0⦌) :
    edgeFamily B (Edge.id x) = constantCylinder B x := by
  apply (cylinderMappingFiberHomEquiv x x).injective
  apply Subtype.ext
  rw [edgeFamily_val, constantCylinder_val, idEdge_yoneda, SSet.comp_const]

/-! ### Opposites -/

/-- Equality in the homotopy category of spaces is preserved by opposites. -/
theorem toKanHomotopyCategory_map_opFunctor_congr {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : toKanHomotopyCategory.map f = toKanHomotopyCategory.map g) :
    toKanHomotopyCategory.map (opFunctor.map f) = toKanHomotopyCategory.map (opFunctor.map g) := by
  have hG : simplicialGeometricWeakEquivalences.IsInvertedBy
      (opFunctor.{u} ⋙ toKanHomotopyCategory) := fun _ _ k hk ↦
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      ((simplicialGeometricWeakEquivalences_opFunctor_map_iff k).2 hk)
  let e := Localization.fac _ hG toKanHomotopyCategory
  have h' := congrArg (Localization.lift _ hG toKanHomotopyCategory).map h
  change (opFunctor ⋙ toKanHomotopyCategory).map f = (opFunctor ⋙ toKanHomotopyCategory).map g
  rw [← NatIso.naturality_1 e f, ← NatIso.naturality_1 e g]
  exact congrArg (fun k ↦ e.inv.app X ≫ k ≫ e.hom.app Y) h'

/-- The family of edges of `C.op` given by a family of edges of `C`. -/
@[expose] def oppositeCylinderFamily {x y : C _⦋0⦌} (a : B ⟶ cylinderMappingFiber x y) :
    B.op ⟶ cylinderMappingFiber (opObjEquiv.symm y) (opObjEquiv.symm x) :=
  opFunctor.map a ≫ (cylinderMappingFiberOpIso x y).hom

theorem oppositeCylinderFamily_congr {x y : C _⦋0⦌} {a b : B ⟶ cylinderMappingFiber x y}
    (h : toKanHomotopyCategory.map a = toKanHomotopyCategory.map b) :
    toKanHomotopyCategory.map (oppositeCylinderFamily a) =
      toKanHomotopyCategory.map (oppositeCylinderFamily b) := by
  rw [oppositeCylinderFamily, oppositeCylinderFamily, Functor.map_comp, Functor.map_comp,
    toKanHomotopyCategory_map_opFunctor_congr h]

/-- Reversal of the interval on a cylinder with the parameter first. -/
private def prismReverse (B : SSet.{u}) : B.op ⊗ (Δ[1] : SSet.{u}) ⟶ (B ⊗ Δ[1]).op :=
  (β_ B.op (Δ[1] : SSet.{u})).hom ≫ (cylinderReverse B).hom ≫
    opFunctor.map (β_ (Δ[1] : SSet.{u}) B).hom

private theorem ι₀_prismReverse (B : SSet.{u}) :
    SSet.ι₀ ≫ prismReverse B = opFunctor.map SSet.ι₁ := by
  rw [prismReverse, ← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, ← Category.assoc,
    cylinderReverse_hom_endpoint, ← Functor.map_comp]
  change opFunctor.map (leftCylinderEndpoint 1 B ≫ _) = _
  rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry,
    Category.comp_id]

private theorem ι₁_prismReverse (B : SSet.{u}) :
    SSet.ι₁ ≫ prismReverse B = opFunctor.map SSet.ι₀ := by
  rw [prismReverse, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, ← Category.assoc,
    cylinderReverse_hom_endpoint, ← Functor.map_comp]
  change opFunctor.map (leftCylinderEndpoint 0 B ≫ _) = _
  rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry,
    Category.comp_id]

private theorem oppositeCylinderFamily_val {x y : C _⦋0⦌} (a : B ⟶ cylinderMappingFiber x y) :
    (cylinderMappingFiberHomEquiv _ _ (oppositeCylinderFamily a)).val =
      (cylinderReverse B).hom ≫ opFunctor.map (cylinderMappingFiberHomEquiv x y a).val :=
  cylinderMappingFiberOpIso_computation x y a

private theorem oppositeCylinderFamily_prism {x y : C _⦋0⦌} (a : B ⟶ cylinderMappingFiber x y) :
    cylinderFamilyPrism (oppositeCylinderFamily a) =
      prismReverse B ≫ opFunctor.map (cylinderFamilyPrism a) := by
  rw [cylinderFamilyPrism, oppositeCylinderFamily_val, prismReverse, cylinderFamilyPrism]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [SymmetricCategory.symmetry_assoc]

private theorem cylinderFamilyPrism_injective {x y : C _⦋0⦌} {a b : B ⟶ cylinderMappingFiber x y}
    (h : cylinderFamilyPrism a = cylinderFamilyPrism b) : a = b := by
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  exact (cancel_epi (β_ B (Δ[1] : SSet.{u})).hom).1 h

/-- The opposite of a constant family of edges is constant. -/
theorem oppositeCylinderFamily_constantCylinder (B : SSet.{u}) (x : C _⦋0⦌) :
    oppositeCylinderFamily (constantCylinder B x) = constantCylinder B.op (opObjEquiv.symm x) := by
  apply cylinderFamilyPrism_injective
  rw [oppositeCylinderFamily_prism, cylinderFamilyPrism_constantCylinder,
    cylinderFamilyPrism_constantCylinder, op_const, SSet.comp_const]

/-- **Composition in the opposite ∞-category.** The opposite of the composite of two families of
edges is the composite of the opposite families in the reverse order. -/
theorem cylinderPostcomposition_op [C.Quasicategory] [C.op.Quasicategory] {x y z : C _⦋0⦌}
    (a : B ⟶ cylinderMappingFiber x y) (b : B ⟶ cylinderMappingFiber y z) :
    toKanHomotopyCategory.map
        (oppositeCylinderFamily (lift a b ≫ cylinderPostcomposition x y z)) =
      toKanHomotopyCategory.map
        (lift (oppositeCylinderFamily b) (oppositeCylinderFamily a) ≫
          cylinderPostcomposition _ _ _) := by
  obtain ⟨L⟩ := CylinderTargetLift.nonempty a b
  let G := (fixedSourceArrowsHomEquiv x L.lift).val
  have h₀ : leftCylinderEndpoint 0 (B ⊗ Δ[1]) ≫ G =
      cylinderFamilyPrism (constantCylinder B x) := by
    rw [cylinderFamilyPrism_constantCylinder]
    exact (fixedSourceArrowsHomEquiv x L.lift).property
  have h₁ : leftCylinderEndpoint 1 (B ⊗ Δ[1]) ≫ G = cylinderFamilyPrism b := by
    rw [fixedSourceArrowsHomEquiv_target, L.target]
  have hs : Δ[1] ◁ SSet.ι₀ ≫ G = (cylinderMappingFiberHomEquiv x y a).val := by
    rw [← fixedSourceArrowsHomEquiv_naturality, L.source, cylinderToFixedSource_probe]
  have ht : Δ[1] ◁ SSet.ι₁ ≫ G = (cylinderMappingFiberHomEquiv x z L.result).val := by
    rw [← fixedSourceArrowsHomEquiv_naturality, ← L.result_fixedSource,
      cylinderToFixedSource_probe]
  let G' : (Δ[1] : SSet.{u}) ⊗ (B.op ⊗ Δ[1]) ⟶ C.op :=
    Δ[1] ◁ prismReverse B ≫ (cylinderReverse (B ⊗ Δ[1])).hom ≫ opFunctor.map G
  have hG' (i j : Fin 2) (hij : i.rev = j) {v w : C _⦋0⦌} (c : B ⟶ cylinderMappingFiber v w)
      (h : leftCylinderEndpoint j (B ⊗ Δ[1]) ≫ G = cylinderFamilyPrism c) :
      leftCylinderEndpoint i (B.op ⊗ Δ[1]) ≫ G' =
        cylinderFamilyPrism (oppositeCylinderFamily c) := by
    subst hij
    have hn : leftCylinderEndpoint i (B.op ⊗ Δ[1]) ≫ Δ[1] ◁ prismReverse B =
        prismReverse B ≫ leftCylinderEndpoint i (B ⊗ Δ[1]).op := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
    rw [oppositeCylinderFamily_prism, ← h, Functor.map_comp, ← cylinderReverse_hom_endpoint,
      reassoc_of% hn, Category.assoc]
  have hE (i : B ⟶ B ⊗ Δ[1]) (i' : B.op ⟶ B.op ⊗ Δ[1])
      (hi : i' ≫ prismReverse B = opFunctor.map i) {v w : C _⦋0⦌}
      (c : B ⟶ cylinderMappingFiber v w)
      (h : Δ[1] ◁ i ≫ G = (cylinderMappingFiberHomEquiv v w c).val) :
      Δ[1] ◁ i' ≫ G' = (cylinderMappingFiberHomEquiv _ _ (oppositeCylinderFamily c)).val := by
    rw [oppositeCylinderFamily_val, ← h, ← MonoidalCategory.whiskerLeft_comp_assoc, hi,
      Functor.map_comp, ← Category.assoc, cylinderReverse_hom_natural, Category.assoc]
  have h := cylinderPostcomposition_square G' (oppositeCylinderFamily L.result)
    (oppositeCylinderFamily (constantCylinder B x)) (oppositeCylinderFamily b)
    (oppositeCylinderFamily a) (hE _ _ (ι₀_prismReverse B) _ ht) (hG' 1 0 rfl _ h₀)
    (hG' 0 1 rfl _ h₁) (hE _ _ (ι₁_prismReverse B) _ hs)
  rw [oppositeCylinderFamily_constantCylinder, cylinderPostcomposition_constant] at h
  rw [← h]
  exact oppositeCylinderFamily_congr L.result_class.symm

end

end HigherToposTheory
